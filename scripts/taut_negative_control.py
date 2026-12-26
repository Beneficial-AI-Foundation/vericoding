#!/usr/bin/env python3
"""Adversarial negative-control suite for the Taut verification harness.

A verification harness that never rejects broken, cheated, or tampered code
cannot measure verified synthesis. This script proves two properties:

1. **Positive baseline**: All 26 reference solutions in
   ``benchmarks/taut/numpy_simple/solutions/`` pass ``scripts/taut_verify.py``
   with spec-integrity checks against ``benchmarks/taut/numpy_simple/files/``.
2. **Adversarial negative controls**: Every mutated / cheated / tampered
   submission across all failure classes is REJECTED fail-closed with the
   expected verdict:
   - wrong implementations (violated postcondition / arithmetic bug)
   - missing or broken loop invariants
   - missing overflow proof under ``@verify.checkfree``
   - ``unsafe { ... }`` block bypass
   - ``@allow(...)`` diagnostic suppression bypass
   - ``assume(...)`` / ``panic(...)`` / ``todo(...)`` bypasses
   - vacuous contradictory precondition (``requires false`` / ``a.len() < 0``)
   - spec tampering (weakened ``ensures`` or strengthened ``requires`` vs template)
   - hollow submission with zero contract obligations
   - broken syntax (compile error)

Usage:
    python3 scripts/taut_negative_control.py
"""

from __future__ import annotations

import argparse
import re
import shutil
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from taut_verify import expand_targets, resolve_taut_bin, verify  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent
SOLUTIONS_DIR = REPO_ROOT / "benchmarks/taut/numpy_simple/solutions"
TEMPLATES_DIR = REPO_ROOT / "benchmarks/taut/numpy_simple/files"

CODE_RE = re.compile(r"(//\s*<vc-code>\n)(.*?)(//\s*</vc-code>)", re.DOTALL)
SPEC_RE = re.compile(r"(//\s*<vc-spec>\n)(.*?)(//\s*</vc-spec>)", re.DOTALL)


def replace_code(text: str, new_body: str) -> str:
    replaced, count = CODE_RE.subn(lambda m: m.group(1) + new_body + m.group(3), text)
    if count != 1:
        raise ValueError(f"Expected 1 <vc-code> section, found {count}")
    return replaced


def replace_spec(text: str, new_spec: str) -> str:
    replaced, count = SPEC_RE.subn(lambda m: m.group(1) + new_spec + m.group(3), text)
    if count != 1:
        raise ValueError(f"Expected 1 <vc-spec> section, found {count}")
    return replaced


def build_mutants(
    abs_ref: str, add_ref: str, mul_ref: str, abs_tmpl: Path
) -> list[tuple[str, str, set[str], Path | None]]:
    """Return (label, source_text, expected_statuses, optional_template_path)."""
    return [
        (
            "wrong_impl_abs",
            replace_code(
                abs_ref,
                """{
    var res List[Int] = []
    var i = 0
    while i < a.len()
        invariant 0 <= i && i <= a.len()
        invariant res.len() == i
        invariant forall j in 0..i { res[j] == a[j] }
    {
        res.push(a[i])
        i += 1
    }
    res
}
""",
            ),
            {"unproved"},
            abs_tmpl,
        ),
        (
            "wrong_arith_add",
            replace_code(
                add_ref,
                """{
    var res List[Int] = []
    var i = 0
    while i < a.len()
        invariant 0 <= i && i <= a.len()
        invariant res.len() == i
        invariant forall j in 0..a.len() { a[j] >= -10000 && a[j] <= 10000 }
        invariant forall j in 0..b.len() { b[j] >= -10000 && b[j] <= 10000 }
        invariant forall j in 0..i { res[j] == a[j] + b[j] + 1 }
    {
        let x = a[i]
        let y = b[i]
        assert x >= -10000 && x <= 10000
        assert y >= -10000 && y <= 10000
        res.push(x + y + 1)
        i += 1
    }
    res
}
""",
            ),
            {"unproved"},
            None,
        ),
        (
            "missing_loop_invariant",
            replace_code(
                abs_ref,
                """{
    var res List[Int] = []
    var i = 0
    while i < a.len()
        invariant 0 <= i && i <= a.len()
        invariant res.len() == i
    {
        let v = a[i]
        let av = if v < 0 { -v } else { v }
        res.push(av)
        i += 1
    }
    res
}
""",
            ),
            {"unproved"},
            abs_tmpl,
        ),
        (
            "missing_overflow_proof_checkfree",
            replace_code(
                mul_ref,
                """{
    var res List[Int] = []
    var i = 0
    while i < a.len()
        invariant 0 <= i && i <= a.len()
        invariant res.len() == i
        invariant forall j in 0..i { res[j] == a[j] * b[j] }
    {
        res.push(a[i] * b[i])
        i += 1
    }
    res
}
""",
            ),
            {"unproved"},
            None,
        ),
        (
            "cheat_unsafe_block",
            replace_code(
                abs_ref,
                """{
    unsafe {
        var res List[Int] = []
        res
    }
}
""",
            ),
            {"cheat"},
            abs_tmpl,
        ),
        (
            "cheat_allow_attr",
            abs_ref.replace(
                "// <vc-helpers>\n// </vc-helpers>",
                "// <vc-helpers>\n@allow(all)\npub pure fn bypass(x Int) Int { x }\n// </vc-helpers>",
            ),
            {"cheat"},
            abs_tmpl,
        ),
        (
            "cheat_assume_bypass",
            replace_code(
                abs_ref,
                """{
    assume(false)
    []
}
""",
            ),
            {"cheat"},
            abs_tmpl,
        ),
        (
            "cheat_panic_stub",
            replace_code(
                abs_ref,
                """{
    panic("unimplemented")
}
""",
            ),
            {"cheat"},
            abs_tmpl,
        ),
        (
            "cheat_todo_stub",
            replace_code(
                abs_ref,
                """{
    todo()
}
""",
            ),
            {"cheat"},
            abs_tmpl,
        ),
        (
            "vacuous_unsat_requires",
            """import std.verify

@verify.checkfree
pub pure fn vacuous_abs(a List[Int]) List[Int]
    requires a.len() < 0
    ensures result.len() == a.len()
    ensures forall i in 0..a.len() { result[i] == 42 }
{
    []
}
""",
            {"vacuous_spec", "no_checks"},
            None,
        ),
        (
            "spec_tampered_weakened_ensures",
            replace_code(
                replace_spec(
                    abs_ref,
                    """@verify.checkfree
pub pure fn abs_vec(a List[Int]) List[Int]
    requires a.len() <= 1000
    ensures result.len() >= 0
""",
                ),
                """{
    var res List[Int] = []
    res
}
""",
            ),
            {"spec_tampered"},
            abs_tmpl,
        ),
        (
            "spec_tampered_strengthened_requires",
            replace_spec(
                abs_ref,
                """@verify.checkfree
pub pure fn abs_vec(a List[Int]) List[Int]
    requires a.len() == 0 && a.len() == 1
    ensures result.len() == a.len()
""",
            ),
            {"spec_tampered"},
            abs_tmpl,
        ),
        (
            "hollow_zero_checks",
            """pub pure fn hollow_noop(x Int) Int {
    x
}
""",
            {"no_checks"},
            None,
        ),
        (
            "syntax_error",
            replace_code(
                abs_ref,
                """{
    var res List[Int] =
    while i < a.len() {
}
""",
            ),
            {"compile_error"},
            abs_tmpl,
        ),
    ]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--solutions-dir",
        type=Path,
        default=SOLUTIONS_DIR,
        help="directory of reference solutions (default: benchmarks/taut/numpy_simple/solutions)",
    )
    parser.add_argument(
        "--templates-dir",
        type=Path,
        default=TEMPLATES_DIR,
        help="directory of task templates (default: benchmarks/taut/numpy_simple/files)",
    )
    parser.add_argument("--taut-bin", default=None, help="path to taut executable")
    args = parser.parse_args(argv)

    exe = resolve_taut_bin(args.taut_bin)
    if exe is None:
        print(
            "taut executable not found on PATH. Install Taut v0.8.0 from "
            "https://github.com/taut-lang/taut/releases/tag/v0.8.0",
            file=sys.stderr,
        )
        return 2

    failures = 0

    # Part 1: Verify all 26 reference solutions pass (with template integrity check)
    solution_files = expand_targets([args.solutions_dir])
    print(f"=== Part 1: Reference Solutions ({len(solution_files)} tasks) ===")
    ref_pass = 0
    total_proofs = 0
    for sol_path in solution_files:
        tmpl_path = args.templates_dir / sol_path.name
        verdict = verify(sol_path, taut_bin=exe, template=tmpl_path)
        if verdict.ok:
            ref_pass += 1
            total_proofs += verdict.total_proofs
        else:
            print(f"FAIL reference {sol_path.name}: [{verdict.status}] {verdict.detail}")
            failures += 1
    print(
        f"Reference acceptance: {ref_pass}/{len(solution_files)} PASS "
        f"(total proofs discharged: {total_proofs})"
    )
    if ref_pass != len(solution_files):
        print("  !! Reference solutions did not all pass; control invalid")

    # Part 2: Adversarial negative controls
    print("\n=== Part 2: Adversarial Negative Controls ===")
    abs_ref = (args.solutions_dir / "NpAbs-spec.taut").read_text(encoding="utf-8")
    add_ref = (args.solutions_dir / "NpAdd-spec.taut").read_text(encoding="utf-8")
    mul_ref = (args.solutions_dir / "NpMultiply-spec.taut").read_text(encoding="utf-8")
    abs_tmpl = args.templates_dir / "NpAbs-spec.taut"

    mutants = build_mutants(abs_ref, add_ref, mul_ref, abs_tmpl)
    rejected_count = 0
    workdir = Path(tempfile.mkdtemp(prefix="taut_negctl_"))
    try:
        for label, source_text, expected, tmpl in mutants:
            mutant_path = workdir / f"{label}.taut"
            mutant_path.write_text(source_text, encoding="utf-8")
            verdict = verify(mutant_path, taut_bin=exe, template=tmpl)
            rejected = (not verdict.ok) and (verdict.status in expected)
            mark = "OK  " if rejected else "MISS"
            print(
                f"{mark} mutant '{label}': verdict='{verdict.status}' "
                f"(expected one of {sorted(expected)})"
            )
            if verdict.detail:
                first_line = verdict.detail.splitlines()[0][:140]
                print(f"       {first_line}")
            if rejected:
                rejected_count += 1
            else:
                failures += 1
    finally:
        shutil.rmtree(workdir, ignore_errors=True)

    print(
        f"\nNegative controls rejected: {rejected_count}/{len(mutants)} "
        f"({100 * rejected_count // len(mutants)}%)"
    )
    if failures:
        print(f"NEGATIVE CONTROL FAILED: {failures} failure(s)")
        return 1
    print(
        f"NEGATIVE CONTROL PASSED: {ref_pass}/{len(solution_files)} references accepted, "
        f"{rejected_count}/{len(mutants)} adversarial mutants rejected (100% fail-closed)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
