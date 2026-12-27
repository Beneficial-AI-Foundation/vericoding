# NumPySimple — Taut

26 seed tasks translated 1:1 from `benchmarks/dafny/numpy_simple` into **Taut** (`v0.8.0`). See [`../README.md`](../README.md) for installation instructions, uniform language adaptations (`@verify.checkfree` bounded 64-bit integers, explicit positive-divisor `floor_div`/`euclid_mod`, opaque `bv32_*` with `reveal(...)`), and the grouped list of the remaining 32 deferred tasks.

| Metric | Value |
|---|---|
| Tasks | 26 |
| Reference solutions passing `scripts/taut_verify.py` | 26 / 26 |
| Total proof obligations discharged | 362 (257 L0-fast, 105 L1-Z3) |
| Contract proofs (`requires`/`ensures`/`invariant`/`@verify.checkfree`) | 296 |
| Runtime safety proofs elided | 57 bounds, 62 overflow-free ops, 9 non-zero divs |
| Farkas kernel audited | 286 |
| Unproved / unknown / vacuous | 0 / 0 / 0 |
| Adversarial negative controls rejected (`scripts/taut_negative_control.py`) | 14 / 14 (100%) |

### Task Groups

- **Element-wise arithmetic & transforms (11)**: `NpAbs`, `NpAdd`, `NpSubtract`, `NpMultiply`, `NpSquare`, `NpSign`, `NpClip`, `NpCopy`, `NpWhere`, `NpZeros`, `NpIsclose`
- **Element-wise comparisons (6)**: `NpEqual`, `NpNotEqual`, `NpGreater`, `NpGreaterEqual`, `NpLess`, `NpLessEqual`
- **Element-wise 32-bit bitwise (3)**: `NpBitwiseAnd`, `NpBitwiseOr`, `NpBitwiseXor`
- **Element-wise Euclidean division & modulo (2)**: `NpFloorDivide`, `NpMod`
- **Reductions & scans (4)**: `NpMax`, `NpMin`, `NpArgmax`, `NpCumSum`
