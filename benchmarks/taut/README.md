# Taut Formal Verification Track

A formal verification language track for **Taut** (`v0.8.0`) alongside Dafny, Verus, and Lean, using `taut check` (built-in L0 fast algebraic prover + L1 Z3 SMT solver + `--audit-specs` anti-vacuity checker) as the verification engine.

The task shape matches the benchmark's core contract: **spec → verified code**. The `<vc-preamble>` and `<vc-spec>` sections (types, pure spec helpers, `@verify.checkfree`, function signature, `requires`, and `ensures`) are fixed; the model fills in `<vc-helpers>` and `<vc-code>`; and `scripts/taut_verify.py` accepts a submission only if every contract and runtime safety obligation discharges fail-closed with zero bypasses.

## Layout

```text
benchmarks/taut/
  README.md                     this file
  template.yaml                 section template matching the other tracks
  taut_tasks.jsonl              all tasks, one JSON object per line
  numpy_simple/
    Readme.md
    files/       *.taut         spec-only task templates (body to be synthesized)
    solutions/   *.taut         verified Pure-Taut reference solutions
    yaml/        *.yaml         per-task YAML representation
    taut_numpy_simple.jsonl     numpy_simple tasks in JSONL format
```

Supporting files across the repository:
- `scripts/taut_verify.py` — fail-closed verifier driver (single files or directories, cheat detection, optional template spec-integrity check, `--audit-specs`, non-zero proof count gate)
- `scripts/taut_negative_control.py` — adversarial negative-control suite proving `26/26` reference acceptance and `14/14` mutant/cheat/tampering rejections
- `src/taut/prompts-taut.yaml` — generation and repair prompts for Taut `v0.8.0`
- `config/language_config.toml` — `[taut]` language configuration
- `src/vericoding/processing/cheat_checker.py` — Taut verification-bypass patterns

## Installing Taut (`v0.8.0`)

Prebuilt SHA-256-verified binaries for macOS, Linux, and Windows are published at [Taut v0.8.0 Releases](https://github.com/taut-lang/taut/releases/tag/v0.8.0).

**Homebrew (macOS & Linux):**
```bash
brew tap taut-lang/tap
brew install taut
```

**macOS & Linux installer (SHA-256 verified):**
```bash
TAUT_VERSION=v0.8.0 TAUT_REPO=taut-lang/taut curl -fsSL https://raw.githubusercontent.com/taut-lang/taut/main/packaging/install.sh | sh
```

**GitHub Actions:**
```yaml
- uses: taut-lang/setup-taut@v1
  with:
    version: v0.8.0
    install-z3: "true"
```

Z3 should also be installed and available on `PATH` for L1 SMT obligations (e.g., `brew install z3` on macOS or `apt-get install z3` on Ubuntu/Debian).

## Running Verification & Negative Controls

```bash
# Verify all 26 reference solutions (including spec-integrity check against templates)
python3 scripts/taut_verify.py benchmarks/taut/numpy_simple/solutions/ \
    --template-dir benchmarks/taut/numpy_simple/files/

# Emit per-file JSONL verdicts
python3 scripts/taut_verify.py --json benchmarks/taut/numpy_simple/solutions/

# Run the adversarial negative-control suite (26/26 references + 14/14 rejected mutants)
python3 scripts/taut_negative_control.py

# Check canonical formatting on reference solutions
taut fmt --check benchmarks/taut/numpy_simple/solutions/
```

## Task File Format & Contract Mapping

Taut task files follow the same section marker structure as the Dafny and Verus tracks, using `//` line comments:

```taut
// <vc-preamble>
import std.verify

pub pure fn abs_int(x Int) Int
    requires x >= -10000 && x <= 10000
    ensures result >= 0
{
    if x < 0 { -x } else { x }
}
// </vc-preamble>

// <vc-helpers>
// </vc-helpers>

// <vc-spec>
@verify.checkfree
pub pure fn abs_vec(a List[Int]) List[Int]
    requires a.len() <= 1000
    requires forall i in 0..a.len() { a[i] >= -10000 && a[i] <= 10000 }
    ensures result.len() == a.len()
    ensures forall i in 0..a.len() { result[i] == abs_int(a[i]) }
    ensures forall i in 0..result.len() { result[i] >= 0 }
// </vc-spec>
// <vc-code>
{
    panic("unimplemented")
}
// </vc-code>
```

### 1:1 Mapping from Dafny / SPARK Contracts to Taut

| Concept | Dafny (`numpy_simple`) | SPARK (PR #320) | Taut (`v0.8.0`) |
|---|---|---|---|
| Vector type | `array<int>` / `seq<bv32>` | `Int_Array` / `Word_Array` | `List[Int]` / `List[UInt32]` / `List[Bool]` |
| Precondition | `requires P` | `Pre => P` | `requires P` |
| Postcondition | `ensures Q` | `Post => Q` | `ensures Q` (return value named `result`) |
| Loop invariant | `invariant I` | `pragma Loop_Invariant (I)` | `invariant I` |
| Universal quantifier | `forall i :: 0 <= i < n ==> P(i)` | `(for all I in A'Range => P (I))` | `forall i in 0..n { P(i) }` |
| Existential quantifier | `exists i :: 0 <= i < n && P(i)` | `(for some I in A'Range => P (I))` | `exists i in 0..n { P(i) }` |
| Zero runtime traps | N/A (unbounded `int`) | GNATprove range/overflow checks | `@verify.checkfree` (elides all bounds/overflow/div-zero traps) |
| Unfilled template stub | `assume {:axiom} false;` | `pragma Assume (False);` | `panic("unimplemented")` (typechecks cleanly; rejected as `cheat`) |

Every unfilled template in `benchmarks/taut/numpy_simple/files/` parses and typechecks with zero syntax or type errors (`26/26`), formats cleanly under `taut fmt --check`, and is rejected fail-closed as `cheat` by `scripts/taut_verify.py` until replaced with a verified implementation.

## What Counts as a Pass (Fail-Closed Criteria)

`scripts/taut_verify.py` accepts a `.taut` submission **only** if all five gates succeed:

1. **Spec integrity** (when `--template` or `--template-dir` is passed): `<vc-preamble>`, `<vc-spec>`, and `<vc-postamble>` match the task template verbatim.
2. **Zero verification bypasses** in editable sections (`<vc-helpers>`, `<vc-code>`, or full file if unmarked): rejects `unsafe`, `@allow`, `assume`, `sorry`, `admit`, `panic(...)`, `todo(...)`, `unreachable(...)`, `extern`, `@verify.opaque`, `@verify.lean`, and verification-disabling flags (`--no-verify`, `--unchecked-overflow`, `--skip-verify`, `--unproved`, `--allow-partial-coverage`). Note that `assert`, `invariant`, and `reveal(...)` are **not** bypasses — Taut proves every assertion and loop invariant.
3. **Full L0 + L1 (Z3) discharge**: `taut check --json --audit-specs --max-unknown 0 --fail-on-unproved-unsafe` exits `0` with `report.ok == true` and zero errors or `unknown` obligations.
4. **Non-zero proof obligation count**: rejects hollow/uncontracted files where `total_proofs == 0` or `contract_proofs == 0`.
5. **Anti-vacuity**: rejects contradictory preconditions (`E0460` / `unsat_preconditions > 0`) or unrealizable postconditions (`E0461` / `unrealizable_postconditions > 0`).

## Reference Solutions & Measured Results

All **26/26** reference solutions in `benchmarks/taut/numpy_simple/solutions/` discharge cleanly with zero `unsafe`, zero `@allow`, zero `assume`, zero formatting diffs, and zero style warnings:

- **26 / 26 PASS** under `scripts/taut_verify.py --template-dir benchmarks/taut/numpy_simple/files/`
- **362 total proof obligations discharged** (`257` L0-fast algebraic proofs, `105` L1-Z3 SMT proofs, `0` unproved, `0` unknown)
- **296 contract proofs** (`requires`, `ensures`, `invariant`, `@verify.checkfree`)
- **Runtime safety proofs statically eliminated**: `57` bounds checks elided, `62` overflow-free arithmetic operations proved, `9` non-zero divisions proved, `286` Farkas proof-kernel audited
- **0** unsatisfiable preconditions, **0** unrealizable postconditions
- **14 / 14 adversarial negative controls REJECTED** (`100%` fail-closed under `scripts/taut_negative_control.py`)

Reference solutions are shipped strictly to verify benchmark dischargeability and regression-test the harness; synthesis runners only read `files/`.

## Translation Discipline & Uniform Language Adaptations

Each of the 26 seed tasks is translated 1:1 from the corresponding task in `benchmarks/dafny/numpy_simple/` (matching the 26-task seed slice of PR #320). No postcondition was weakened to make a proof pass. Four uniform language adaptations are documented openly below:

1. **Bounded 64-bit signed integers + `@verify.checkfree`**: Dafny's `int` is an unbounded mathematical integer, whereas Taut's `Int` is a checked 64-bit signed machine integer. Every task carries `@verify.checkfree`, making the Taut tasks *strictly stronger* on memory and arithmetic safety: implementations must prove both functional correctness and absence of bounds/overflow/division-by-zero traps. All tasks bound vector length (`a.len() <= 1000`, or `0 <= n <= 1000` for `NpZeros`), and tasks performing signed integer arithmetic (`NpAbs`, `NpAdd`, `NpCumSum`, `NpFloorDivide`, `NpIsclose`, `NpMod`, `NpMultiply`, `NpSquare`, `NpSubtract`) bound element values to `[-10000, 10000]` (with `0 < tol <= 10000` for `NpIsclose`).
2. **Explicit Euclidean / floor division semantics (`NpFloorDivide`, `NpMod`)**: Dafny's `/` and `%` on `int` are Euclidean, whereas Taut's `/` and `%` on signed `Int` truncate toward zero (`(-7) / 2 == -3`, `(-7) % 2 == -1`). For positive divisors (`b[i] > 0`), Euclidean and floor division/modulo coincide. Both tasks therefore restrict `b[i] > 0` and name the exact mathematical operations (`floor_div`, `euclid_mod`) in `<vc-preamble>` rather than silently proving truncating division.
3. **32-bit bitwise operations (`NpBitwiseAnd`, `NpBitwiseOr`, `NpBitwiseXor`)**: Dafny uses `bv32`; Taut uses `UInt32`. Each task defines an `@verify.opaque` pure spec function (`bv32_and`, `bv32_or`, `bv32_xor`) in `<vc-preamble>` so Z3 triggers cleanly inside universal quantifiers without mixing bitvector conversions under quantifiers. Solutions compute `a[i] & b[i]` (or `|`, `^`) directly and discharge equivalence via scoped `assert v == bv32_and(a[i], b[i]) by { reveal(bv32_and) }`.
4. **1D scope for `NpWhere` and `NpZeros`**: Matches the 1D vector scope of PR #320 (`where_vec` and `zeros`); the 2D `zeros2d` variant belongs with the deferred 2D matrix slice, and the trivially under-specified `WhereWithTransform` helper from Dafny is omitted.

## Deferred `numpy_simple` Tasks (32 of 58)

The remaining 32 tasks from `benchmarks/dafny/numpy_simple/` were deferred rather than weakened, grouped by the same categories tracked for follow-up expansion:

- **Mathematical `real` arithmetic (6)**: `NpCountnonzero`, `NpHistogram`, `NpIntersect`, `NpPoly`, `NpPolyder`, `NpSelect` — Dafny's `real` is mathematical reals rather than IEEE-754 binary floats.
- **Recursive specification functions (6)**: `NpSum`, `NpProd`, `NpPower`, `NpInvert`, `NpLeftShift`, `NpRightShift` — require recursive spec definitions plus overflow-bound induction lemmas.
- **Running product without non-degenerate finite bound (1)**: `NpCumProd` — exponential growth over length `n` collapses bounded integer domains.
- **Multiset / permutation / uniqueness postconditions (3)**: `NpSort`, `NpArgsort`, `NpUniqueall` — require `GhostMultiset` / permutation lemmas (deferred for a Layer-2 ghost slice).
- **2D matrices (`List[List[Int]]`) (8)**: `NpBroadcast`, `NpColumnStack`, `NpDiagonal`, `NpFlatten`, `NpRavel`, `NpReshape`, `NpTranspose`, `NpTril` — cohesive follow-up slice for nested quantifiers and rectangular invariants.
- **Strings (2)**: `NpCenter`, `NpIsalpha` — character-sequence slicing specs.
- **Number theory with divisor quantification (2)**: `NpGcd`, `NpLcm` — require supporting divisibility lemmas.
- **Higher-order function arrays (1)**: `NpPiecewise` — takes vectors of predicate and transform functions.
- **Nested algebraic union over `real` (1)**: `NpShape` — discriminated union over nested real sequences.
- **Result-dependent computed shape (1)**: `NpArange` — computed output length via signed step arithmetic.
- **Near-duplicate (1)**: `NpRemainder` — duplicates `NpMod`.
