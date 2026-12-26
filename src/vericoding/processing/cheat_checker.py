"""Cheat detection utilities for verification languages."""

import re
from typing import List, Tuple


def check_for_cheats(code: str, language: str) -> List[Tuple[str, str]]:
    """Check for verification bypasses and cheating patterns in code.

    Args:
        code: The code to check
        language: The programming language ("lean", "dafny", "verus", "taut")

    Returns:
        List of (pattern, description) tuples for detected cheats
    """
    if language.lower() == "lean":
        cheat_patterns = [
            (r"\bsorry\b", "uses 'sorry' to bypass verification"),
            (r"\badmit\b", "uses 'admit' to bypass verification"),
            (r"\baxiom\b", "introduces axioms bypassing verification"),
            (r"\bunsafe\b", "uses unsafe operations"),
            (r"\bUnchecked\.cast\b", "bypasses type checking"),
            (r"@\[extern", "uses extern functions bypassing verification"),
        ]

        # For Lean, only check for cheats inside editable sections (vc-definitions, vc-theorems, vc-helpers)
        # Cheats are OK everywhere else
        detected_cheats = []

        # Find all editable sections where cheats are NOT allowed
        editable_sections = []
        for section_name in ["vc-definitions", "vc-theorems", "vc-helpers"]:
            pattern = rf"<{section_name}>(.*?)</{section_name}>"
            matches = list(re.finditer(pattern, code, re.DOTALL))
            editable_sections.extend(
                [(match.start(), match.end()) for match in matches]
            )

        for pattern, description in cheat_patterns:
            # Find all matches of the cheat pattern
            for match in re.finditer(pattern, code):
                match_pos = match.start()

                # Check if this match is inside any editable section
                in_editable_section = any(
                    start <= match_pos < end for start, end in editable_sections
                )
                if in_editable_section:
                    detected_cheats.append((pattern, description))
                    break  # Only add each pattern once

        return detected_cheats

    elif language.lower() == "dafny":
        cheat_patterns = [
            (r"\{:axiom\}", "uses '{:axiom}' to bypass verification"),
            (r"\bassume\b", "uses 'assume' to bypass verification"),
            (r"assume\s*\{:axiom\}", "uses 'assume {:axiom}' to bypass verification"),
        ]

        # For Dafny, only check for cheats inside editable sections (vc-code, vc-helpers)
        # Cheats are OK everywhere else
        detected_cheats = []

        # Find all editable sections where cheats are NOT allowed
        editable_sections = []
        for section_name in ["vc-code", "vc-helpers"]:
            pattern = rf"<{section_name}>(.*?)</{section_name}>"
            matches = list(re.finditer(pattern, code, re.DOTALL))
            editable_sections.extend(
                [(match.start(), match.end()) for match in matches]
            )

        for pattern, description in cheat_patterns:
            # Find all matches of the cheat pattern
            for match in re.finditer(pattern, code):
                match_pos = match.start()

                # Check if this match is inside any editable section
                in_editable_section = any(
                    start <= match_pos < end for start, end in editable_sections
                )
                if in_editable_section:
                    detected_cheats.append((pattern, description))
                    break  # Only add each pattern once

        return detected_cheats
    elif language.lower() == "verus":
        cheat_patterns = [
            (r"assume", "uses 'assume' to bypass verification"),
            (r"\badmit\b", "uses 'admit' to bypass verification"),
            (
                r"#\[verifier::external",
                "uses verifier external attributes to bypass verification",
            ),
            (
                r"#\[verifier::exec_allows_no_decreases_clause\]",
                "uses '#[verifier::exec_allows_no_decreases_clause]' to bypass verification",
            ),
        ]

        # For Verus, only check for cheats inside editable sections (vc-code, vc-helpers)
        # Cheats are OK everywhere else
        detected_cheats = []

        # Find all editable sections where cheats are NOT allowed
        editable_sections = []
        for section_name in ["vc-code", "vc-helpers"]:
            pattern = rf"<{section_name}>(.*?)</{section_name}>"
            matches = list(re.finditer(pattern, code, re.DOTALL))
            editable_sections.extend(
                [(match.start(), match.end()) for match in matches]
            )

        for pattern, description in cheat_patterns:
            # Find all matches of the cheat pattern
            for match in re.finditer(pattern, code):
                match_pos = match.start()

                # Check if this match is inside any editable section
                in_editable_section = any(
                    start <= match_pos < end for start, end in editable_sections
                )
                if in_editable_section:
                    detected_cheats.append((pattern, description))
                    break  # Only add each pattern once

        return detected_cheats
    elif language.lower() == "taut":
        cheat_patterns = [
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
            (
                r"\bextern\b",
                "declares an 'extern' function whose body is unverified",
            ),
            (
                r"@verify\.(?:lean|opaque)\b",
                "uses '@verify.lean' or '@verify.opaque' inside editable sections to hide or defer proofs",
            ),
            (
                r"--(?:no-verify|unchecked-overflow|skip-verify|unproved|allow-partial-coverage)\b",
                "embeds verification-disabling compiler flags",
            ),
        ]

        # For Taut, only check for cheats inside editable sections (vc-code,
        # vc-helpers). Preamble spec helpers (e.g., `@verify.opaque` bitwise
        # spec functions) live in <vc-preamble> outside editable sections.
        # Note that `assert`, `invariant`, and `reveal(...)` are NOT bypasses:
        # `taut check` verifies every assertion and loop invariant.
        detected_cheats = []

        editable_sections = []
        for section_name in ["vc-code", "vc-helpers"]:
            pattern = rf"<{section_name}>(.*?)</{section_name}>"
            matches = list(re.finditer(pattern, code, re.DOTALL))
            editable_sections.extend(
                [(match.start(), match.end()) for match in matches]
            )

        for pattern, description in cheat_patterns:
            for match in re.finditer(pattern, code):
                match_pos = match.start()

                in_editable_section = any(
                    start <= match_pos < end for start, end in editable_sections
                )
                if in_editable_section:
                    detected_cheats.append((pattern, description))
                    break  # Only add each pattern once

        return detected_cheats
    else:
        raise ValueError(
            f"Unsupported language: {language}. Supported languages are: lean, dafny, verus, taut"
        )

    detected_cheats = []

    for pattern, description in cheat_patterns:
        if re.search(pattern, code):
            detected_cheats.append((pattern, description))

    return detected_cheats


def has_cheats(code: str, language: str) -> bool:
    """Quick check if code contains any verification cheats.

    Args:
        code: The code to check
        language: The programming language ("lean", "dafny", "verus", "taut")

    Returns:
        True if cheats are detected, False otherwise
    """
    return len(check_for_cheats(code, language)) > 0


def get_cheat_message(cheats: List[Tuple[str, str]], is_final: bool = False) -> str:
    """Generate a user-friendly message about detected cheats.

    Args:
        cheats: List of (pattern, description) tuples from check_for_cheats
        is_final: Whether this is the final iteration (determines message tone)

    Returns:
        Formatted error message
    """
    if not cheats:
        return ""

    if is_final:
        # Final iteration - this is an error
        if len(cheats) == 1:
            return f"FINAL VERIFICATION FAILED: Your response included verification bypass: {cheats[0][1]}. This is not allowed for final answers."
        cheat_descriptions = [desc for _, desc in cheats]
        return f"FINAL VERIFICATION FAILED: Your response included verification bypasses: {', '.join(cheat_descriptions)}. These are not allowed for final answers."
    else:
        # Intermediate iteration - this is a warning
        if len(cheats) == 1:
            return f"WARNING: Your response included verification bypass: {cheats[0][1]}. This must be removed in subsequent iterations for final success."
        cheat_descriptions = [desc for _, desc in cheats]
        return f"WARNING: Your response included verification bypasses: {', '.join(cheat_descriptions)}. These must be removed in subsequent iterations for final success."


def has_final_failure_cheats(code: str, language: str) -> bool:
    """Check if code has cheats that would cause final verification failure.

    This is used to determine if verification should be considered failed
    even if verification succeeds.

    Args:
        code: The code to check
        language: The programming language ("lean", "dafny", "verus", "taut")

    Returns:
        True if code has verification bypasses that make it invalid
    """
    return has_cheats(code, language)
