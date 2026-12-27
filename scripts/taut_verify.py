#!/usr/bin/env python3
"""Fail-closed verification driver for the Taut language track.

A Taut task file (``.taut``) uses standard vericoding section markers written
as line comments::

    // <vc-preamble> ... // </vc-preamble>
    // <vc-helpers>  ... // </vc-helpers>
    // <vc-spec>     ... // </vc-spec>
    // <vc-code>     ... // </vc-code>

The driver enforces all of the following before accepting a submission:

1. Spec integrity (when ``--template`` or ``--template-dir`` is supplied):
   ``<vc-preamble>``, ``<vc-spec>``, and ``<vc-postamble>`` must match the
   original task template verbatim.
2. Cheat/bypass rejection: editable sections (``<vc-helpers>``, ``<vc-code>``,
   or the full file if unmarked) must not contain ``unsafe``, ``@allow``,
   ``assume``, ``sorry``, ``admit``, ``panic(``, ``todo(``, ``unreachable(``,
   ``extern``, ``@verify.opaque``, ``@verify.lean``, or verification-disabling
   flags.
3. Full L0 + L1 (Z3) verification via ``taut check --audit-specs --json
   --max-unknown 0 --fail-on-unproved-unsafe`` with zero diagnostics.
4. Non-zero proof obligation check: rejects hollow submissions where Taut
   discharged zero total proofs or zero contract proofs.
5. Anti-vacuity check: rejects submissions where ``--audit-specs`` detects
   unsatisfiable preconditions or unrealizable postconditions.

Usage:
    python3 scripts/taut_verify.py FILE_OR_DIR [FILE_OR_DIR ...] [--json]
    python3 scripts/taut_verify.py benchmarks/taut/numpy_simple/solutions/ \
        --template-dir benchmarks/taut/numpy_simple/files/

Exit status is 0 when all targets pass, 1 when any target fails, and 2 when
the ``taut`` executable cannot be located.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import asdict, dataclass
from pathlib import Path

CHEAT_PATTERNS: list[tuple[str, str]] = [
    (r"\bunsafe\b", "uses 'unsafe' to bypass safety verification"),
    (r"@allow\b", "uses '@allow' to silence compiler or verifier checks"),
    (r"\bassume\b", "uses 'assume' to bypass verification"),
    (r"\bsorry\b", "uses 'sorry' to bypass verification"),
    (r"\badmit\b", "uses 'admit' to bypass verification"),
    (r"\bpanic\s*\(", "uses 'panic(...)' instead of satisfying the contract"),
    (r"\btodo\s*\(", "uses 'todo(...)' placeholder instead of an implementation"),
    (
        r"\bunreachable\s*\(",
        "uses 'unreachable(...)' to bypass branch verification",
    ),
    (r"\bextern\b", "declares an 'extern' function whose body is unverified"),
    (
        r"@verify\.(?:lean|opaque)\b",
        "uses '@verify.lean' or '@verify.opaque' inside editable sections to hide or defer proofs",
    ),
    (
        r"--(?:no-verify|unchecked-overflow|skip-verify|unproved|allow-partial-coverage)\b",
        "embeds verification-disabling compiler flags",
    ),
]

SECTION_RE = re.compile(
    r"//\s*<(?P<name>vc-[a-z]+)>\s*\n(?P<body>.*?)\n?[ \t]*//\s*</(?P=name)>",
    re.DOTALL,
)

EDITABLE_SECTIONS = ("vc-helpers", "vc-code")
FIXED_SECTIONS = ("vc-preamble", "vc-spec", "vc-postamble")


@dataclass
class Verdict:
    """Outcome of verifying one Taut task file."""

    file: str
    status: str  # "pass" | "cheat" | "spec_tampered" | "compile_error" | "no_checks" | "vacuous_spec" | "unproved" | "tool_error"
    total_proofs: int = 0
    l0_fast_proofs: int = 0
    l1_smt_proofs: int = 0
    contract_proofs: int = 0
    bounds_checks_elided: int = 0
    overflow_free_ops: int = 0
    nonzero_divs_proved: int = 0
    farkas_kernel_audited: int = 0
    unsat_preconditions: int = 0
    unrealizable_postconditions: int = 0
    detail: str = ""

    @property
    def ok(self) -> bool:
        return self.status == "pass"


def parse_sections(text: str) -> dict[str, str]:
    """Return the vc-* sections found in a task file, keyed by tag name."""
    normalized = text.replace("\r\n", "\n")
    return {m.group("name"): m.group("body") for m in SECTION_RE.finditer(normalized)}


def check_spec_integrity(candidate_text: str, template_text: str) -> str | None:
    """Return an error description if fixed spec sections differ from template."""
    cand_sections = parse_sections(candidate_text)
    tmpl_sections = parse_sections(template_text)
    if not tmpl_sections:
        return None
    for name in FIXED_SECTIONS:
        if name in tmpl_sections:
            if name not in cand_sections:
                return f"missing fixed section <{name}>"
            if cand_sections[name].strip() != tmpl_sections[name].strip():
                return f"fixed section <{name}> was modified relative to template"
    for name in EDITABLE_SECTIONS:
        if name in tmpl_sections and name not in cand_sections:
            return f"missing editable section <{name}>"
    return None


def check_for_cheats(text: str) -> list[tuple[str, str]]:
    """Detect verification bypasses in editable sections (or whole file if unmarked)."""
    sections = parse_sections(text)
    if sections:
        haystack = "\n".join(sections.get(name, "") for name in EDITABLE_SECTIONS)
    else:
        haystack = text
    found: list[tuple[str, str]] = []
    for pattern, description in CHEAT_PATTERNS:
        if re.search(pattern, haystack):
            found.append((pattern, description))
    return found


def resolve_taut_bin(explicit: str | None = None) -> str | None:
    """Locate the taut executable."""
    if explicit:
        return explicit if Path(explicit).is_file() else shutil.which(explicit)
    env_bin = os.environ.get("TAUT_PATH")
    if env_bin:
        return env_bin if Path(env_bin).is_file() else shutil.which(env_bin)
    return shutil.which("taut")


def _extract_json(stdout: str) -> dict | None:
    """Extract JSON payload emitted by `taut check --json`."""
    stripped = stdout.strip()
    if not stripped:
        return None
    start = stripped.find("{")
    if start == -1:
        return None
    try:
        return json.loads(stripped[start:])
    except json.JSONDecodeError:
        return None


def _is_compile_error(diagnostics: list[dict]) -> bool:
    for diag in diagnostics:
        code = str(diag.get("code", ""))
        if code.startswith(("E01", "E02", "E03")):
            return True
    return False


def _is_vacuous_spec_error(diagnostics: list[dict]) -> bool:
    for diag in diagnostics:
        code = str(diag.get("code", ""))
        if code in ("E0460", "E0461"):
            return True
    return False


def _format_diagnostics(diagnostics: list[dict]) -> str:
    lines: list[str] = []
    for diag in diagnostics:
        code = diag.get("code", "ERR")
        msg = diag.get("message", "")
        span = diag.get("span") or {}
        line = span.get("line")
        loc = f"line {line}: " if line else ""
        lines.append(f"[{code}] {loc}{msg}")
        for note in diag.get("notes") or []:
            lines.append(f"  note: {note}")
    return "\n".join(lines)


def verify(
    path: Path,
    taut_bin: str | None = None,
    timeout: int = 120,
    template: Path | None = None,
    audit_specs: bool = True,
) -> Verdict:
    """Verify a single Taut task file fail-closed."""
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return Verdict(file=str(path), status="tool_error", detail=str(exc))

    if template is not None:
        try:
            tmpl_text = template.read_text(encoding="utf-8")
        except OSError as exc:
            return Verdict(
                file=str(path),
                status="tool_error",
                detail=f"could not read template {template}: {exc}",
            )
        tamper_err = check_spec_integrity(text, tmpl_text)
        if tamper_err is not None:
            return Verdict(
                file=str(path),
                status="spec_tampered",
                detail=tamper_err,
            )

    cheats = check_for_cheats(text)
    if cheats:
        return Verdict(
            file=str(path),
            status="cheat",
            detail="; ".join(description for _, description in cheats),
        )

    exe = resolve_taut_bin(taut_bin)
    if not exe:
        return Verdict(
            file=str(path),
            status="tool_error",
            detail="taut executable not found on PATH (set TAUT_PATH or install Taut v0.8.0)",
        )

    cmd = [exe, "check", "--json", "--max-unknown", "0", "--fail-on-unproved-unsafe"]
    if audit_specs:
        cmd.append("--audit-specs")
    cmd.append(str(path))

    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return Verdict(
            file=str(path),
            status="tool_error",
            detail=f"taut check timed out after {timeout}s",
        )
    except OSError as exc:
        return Verdict(file=str(path), status="tool_error", detail=str(exc))

    payload = _extract_json(proc.stdout)
    combined = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()

    if payload is None:
        if (
            "parse error" in combined.lower()
            or "syntax error" in combined.lower()
            or "expected " in combined.lower()
            or "error:" in combined.lower()
        ):
            return Verdict(
                file=str(path),
                status="compile_error",
                detail=combined[:2000],
            )
        return Verdict(
            file=str(path),
            status="tool_error",
            detail=f"taut check did not produce JSON output (exit={proc.returncode}): {combined[:2000]}",
        )

    report = payload.get("report", payload)
    spec_audit = payload.get("spec_audit") or {}
    summary = report.get("summary") or {}
    audit_summary = spec_audit.get("summary") or {}
    diagnostics = report.get("diagnostics") or []

    total_proofs = int(summary.get("total_proofs", 0))
    l0_fast = int(summary.get("l0_fast_proofs", 0))
    l1_smt = int(summary.get("l1_smt_proofs", 0))
    contract_proofs = int(summary.get("contract_proofs", 0))
    bounds_elided = int(summary.get("bounds_checks_elided", 0))
    overflow_free = int(summary.get("overflow_free_ops", 0))
    nonzero_divs = int(summary.get("nonzero_divs_proved", 0))
    farkas_audited = int(summary.get("farkas_kernel_audited", 0))
    unsat_pre = int(audit_summary.get("unsat_preconditions", 0))
    unrealizable_post = int(audit_summary.get("unrealizable_postconditions", 0))

    common_metrics = {
        "total_proofs": total_proofs,
        "l0_fast_proofs": l0_fast,
        "l1_smt_proofs": l1_smt,
        "contract_proofs": contract_proofs,
        "bounds_checks_elided": bounds_elided,
        "overflow_free_ops": overflow_free,
        "nonzero_divs_proved": nonzero_divs,
        "farkas_kernel_audited": farkas_audited,
        "unsat_preconditions": unsat_pre,
        "unrealizable_postconditions": unrealizable_post,
    }

    if not report.get("ok", False) or proc.returncode != 0:
        if _is_compile_error(diagnostics):
            status = "compile_error"
        elif _is_vacuous_spec_error(diagnostics) or unsat_pre > 0 or unrealizable_post > 0:
            status = "vacuous_spec"
        else:
            status = "unproved"
        detail = _format_diagnostics(diagnostics) or combined
        return Verdict(
            file=str(path),
            status=status,
            detail=detail[:2000],
            **common_metrics,
        )

    if unsat_pre > 0 or unrealizable_post > 0:
        findings = [
            f"[{f.get('code')}] {f.get('fn_name')}: {f.get('message')}"
            for f in (spec_audit.get("findings") or [])
            if f.get("kind") in ("unsat_precondition", "unrealizable_postcondition")
        ]
        return Verdict(
            file=str(path),
            status="vacuous_spec",
            detail="\n".join(findings)
            or f"spec audit flagged unsat_preconditions={unsat_pre}, unrealizable_postconditions={unrealizable_post}",
            **common_metrics,
        )

    if total_proofs == 0 or contract_proofs == 0:
        return Verdict(
            file=str(path),
            status="no_checks",
            detail=(
                f"taut check discharged too few obligations "
                f"(total_proofs={total_proofs}, contract_proofs={contract_proofs}); "
                f"hollow or uncontracted code is rejected fail-closed"
            ),
            **common_metrics,
        )

    return Verdict(
        file=str(path),
        status="pass",
        **common_metrics,
    )


def expand_targets(targets: list[Path]) -> list[Path]:
    """Expand file and directory arguments into a deterministic sorted list of .taut files."""
    files: list[Path] = []
    for target in targets:
        if target.is_dir():
            files.extend(sorted(p for p in target.rglob("*.taut") if p.is_file()))
        else:
            files.append(target)
    return files


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Taut vericoding task file(s) or directories fail-closed."
    )
    parser.add_argument(
        "targets",
        nargs="+",
        type=Path,
        help="task .taut file(s) or directory(ies) containing .taut files",
    )
    parser.add_argument(
        "--taut-bin",
        default=None,
        help="path to taut executable (default: $TAUT_PATH or 'taut' on PATH)",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=120,
        help="per-file verification timeout in seconds (default: 120)",
    )
    parser.add_argument(
        "--template",
        type=Path,
        default=None,
        help="original task template .taut file for single-file spec-integrity verification",
    )
    parser.add_argument(
        "--template-dir",
        type=Path,
        default=None,
        help="directory of original task templates matched by filename for spec-integrity verification",
    )
    parser.add_argument(
        "--no-audit-specs",
        action="store_true",
        help="skip --audit-specs (enabled by default)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="emit JSON lines (one Verdict object per file)",
    )
    args = parser.parse_args(argv)

    exe = resolve_taut_bin(args.taut_bin)
    if exe is None:
        print(
            "taut executable not found on PATH. Install Taut v0.8.0 from "
            "https://github.com/taut-lang/taut/releases/tag/v0.8.0",
            file=sys.stderr,
        )
        return 2

    files = expand_targets(args.targets)
    if not files:
        print("No .taut files found in targets.", file=sys.stderr)
        return 1

    if args.template is not None and len(files) != 1:
        print("--template may only be used with a single target file (use --template-dir for batches).", file=sys.stderr)
        return 2

    passed = 0
    failed = 0
    sum_total = 0
    sum_l0 = 0
    sum_l1 = 0
    sum_contracts = 0

    for path in files:
        tmpl = args.template
        if tmpl is None and args.template_dir is not None:
            candidate_tmpl = args.template_dir / path.name
            if candidate_tmpl.is_file():
                tmpl = candidate_tmpl
            else:
                verdict = Verdict(
                    file=str(path),
                    status="spec_tampered",
                    detail=f"matching template not found in {args.template_dir}: {path.name}",
                )
                if args.json:
                    print(json.dumps(asdict(verdict)))
                else:
                    print(f"FAIL  {path.name}  [{verdict.status}]  {verdict.detail}")
                failed += 1
                continue

        verdict = verify(
            path,
            taut_bin=exe,
            timeout=args.timeout,
            template=tmpl,
            audit_specs=not args.no_audit_specs,
        )
        sum_total += verdict.total_proofs
        sum_l0 += verdict.l0_fast_proofs
        sum_l1 += verdict.l1_smt_proofs
        sum_contracts += verdict.contract_proofs

        if args.json:
            print(json.dumps(asdict(verdict)))
        else:
            mark = "PASS" if verdict.ok else "FAIL"
            extra = (
                f"{verdict.total_proofs} proofs "
                f"(L0={verdict.l0_fast_proofs}, L1-Z3={verdict.l1_smt_proofs}, "
                f"contracts={verdict.contract_proofs})"
            )
            print(f"{mark}  {path.name}  [{verdict.status}]  {extra}")
            if verdict.detail:
                for line in verdict.detail.splitlines()[:10]:
                    print(f"        {line}")

        if verdict.ok:
            passed += 1
        else:
            failed += 1

    if not args.json and len(files) > 1:
        print(
            f"\nSummary: {passed}/{len(files)} PASS, {failed} FAIL "
            f"(total proofs: {sum_total}, L0-fast: {sum_l0}, L1-Z3: {sum_l1}, "
            f"contract proofs: {sum_contracts})"
        )

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
