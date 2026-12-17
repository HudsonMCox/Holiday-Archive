# Dynamic Optimality Conjecture — Research Progress Dossier

## 1. Overarching Problem and Geometric Framework

The **Dynamic Optimality Conjecture** (Sleator & Tarjan, 1985) asks whether an online binary search tree (BST) algorithm—such as Splay Trees or Greedy BST—achieves total access cost within a universal constant factor `O(1)` of the optimal offline BST algorithm `OPT(X)` on every access sequence `X`.

Using the geometric equivalence of Demaine, Harmon, Iacono, and Pătrașcu (2009), any BST execution on a permutation `P` of `{0, ..., n - 1}` corresponds bijectively to an **arborally satisfied** binary grid `M ≥ P` in `{0, 1}^{n × n}` (every axis-aligned rectangle with two `1`s at opposite corners contains at least one additional `1`), with total BST cost equal to `∑ M_{t,x}`.

This archive develops a **1D Mojette–Radon & Skyline-Potential program** pairing **9 machine-checked Lean 4 + Mathlib4 (`v4.36.0`) modules (112 theorems, `0 sorry`, `0 warnings`, clean `#print axioms`)** with **9 zero-dependency Pure-Rust (`-O`) exact verifiers**.

---

## 2. Formal Lean 4 Verification Summary (112 Verified Theorems, `0 sorry`)

Every theorem across all **9 Lean 4 modules** in `lean/DynamicOptimality/` compiles cleanly via `lake env lean` (`rc = 0`, `0` warnings, `0 sorry`, `0 admit`, `0 native_decide`, standard Lean axioms only):

1. **`MojetteRadonLowerBounds.lean` (13 theorems):**
   - Exact 1D Mojette–Radon mass conservation across 4 angles (`|`, `—`, `/`, `\`), multi-angle backprojection toll duality, 2D transpose symmetry (`OPT(P) = OPT(Pᵀ)`), exact `2n + |IRB| ≤ 2·OPT`, 4-angle union dominance, exact `Identity` anti-diagonal zero-gap optimality (`OPT = 2n - 1`), universal reduction from 4-angle 1D Radon IRB to Dynamic Optimality, `Finset.range` dyadic layer sum, counterexample refutation of single-angle tightness, and two `6×6` integer SOS positivity certificates.
2. **`SeamFreeThreeGridPeeling.lean` (12 theorems):**
   - Eliminates rigid Haar dyadic seams via Three-Grid 3-shift overlapping corridors (`width ∈ [3w, 6w)`) and Multi-Front Peeling; formalizes peeling monotonicity, 4-angle Mojette–Parseval coercivity (`3‖f‖² ≤ Vert² + Horiz² + Diag² + AntiDiag²`), corridor interloper clearance, `99%`-capture ratio preservation, local charging & trap-ceiling `≤ 2` bridges, `Finset.range` 3-shift window sum, and two `6×6` SOS certificates.
3. **`ThreeTypeGreedyDecomposition.lean` (13 theorems):**
   - Partitions every extra `o`-dot placed by Greedy BST into **3 exact geometric types**: **Type 1 (`Direct-X`)**, **Type 2A (`Opposite-Side Z-Switch`)**, and **Type 2B (`Same-Side Funnel Squeeze`)**; formalizes column Z-switch dominance by 1D vertical alternations (`0 / 5,040` violations at `n = 7`), Three-Grid Wilber soundness (`W₁₀ + W₁₁ + W₁₂ ≤ 6·OPT`), strict distance shrinkage on Type-2B squeezes, exact Staircase Trap formula (`Extra = 2n - 3`, refuting naive vertical-only local window charging while proving `Greedy = 3n - 3 ≤ 2·OPT` via diagonal funnel charging), Greedy own-IRB self-certification, and two `6×6` SOS certificates.
4. **`UniversalBuryingAndGlobalCharging.lean` (11 theorems):**
   - Formally proves the unconditional **Piece #1 Type-1 Burying Law** (`B(n) ≤ n` by induction: every input dot is permanently buried after its first direct hit), Piece #2 funnel-squeeze reduction (`T2B ≤ (n + W₂)/2 ⟹ T2B ≤ OPT`), Piece #3 global Three-Grid Z-switch reduction (`T2A ≤ W₃/3 ⟹ T2A ≤ 2·OPT`), **Master Three-Piece `5·OPT` Assembly Theorem**, global `Extra ≤ (2/3)W₃ ⟹ Greedy ≤ 5·OPT`, adversarial `T2B` slack (`5·Greedy ≤ 26·OPT`), `Finset.range` dyadic powers sum, and two `6×6` SOS certificates.
5. **`PrepaidBuryingAndWilber2Tightness.lean` (14 theorems):**
   - Formalizes single-use prepaid-token burying (`reuse ≤ 1` universally), internal/injected Z-switch splitting, sharp **Wilber-2 Funnel Tightness Theorem** (`2·Greedy ≤ 7n + 3·W₂ - 2 ≤ 10·OPT`), general parameterized `(2 + 2C + 2D)·OPT` reduction, dual-channel Three-Grid + Funnel combination, `BitReversal` asymptotic funnel envelope, injection bounce-scale climb, honest refutation of universal distance-shrinkage on injections, and two `6×6` SOS certificates.
6. **`SkylinePotentialTelescope.lean` (10 theorems):**
   - Formalizes row-by-row 1D skyline potential surplus reduction (`T2A ≤ W₂ + c·n ⟹ Greedy ≤ (4 + c)·OPT`), negative-surplus **`Greedy ≤ 4·OPT`** (observed across all random sequences up to `n = 512`), adversarial surplus margin **`Greedy ≤ 4.82·OPT`**, exact `StaircaseDrop` discharge (`+62 → +2`), `DirSw` final-row exact cancellation, Greedy skyline-switch bridge, counterexample refutation of zero-potential row bounds, and two `6×6` SOS certificates.
7. **`SynthesizedSkylineCartesianPotential.lean` (12 theorems):**
   - Formalizes zero-boundary non-negativity for superlinear potentials (`Φ(0) = 0, Φ(n) ≥ 0` drops out cleanly at `t = n` even when `CartLog = Θ(n log n)`), quarter-integer scaling of `Φ_clean = DistinctHeights + (1/4)·DirSw + (1/4)·CartLog` (`78×` collapse on `StairDrop_512`, `24×` collapse on `Nested_512`), `c_w = 2` funnel-weighted Dynamic Optimality bridge, exact `+2` `StaircaseDrop` discharge, isolated log-spike linearity, honest refutation of unmerged-tie `CartLog` shortcuts, and two `6×6` SOS certificates.
8. **`OuterEnvelopeCockedPotential.lean` (13 theorems):**
   - Formalizes the outer-envelope cocked potential `EnvCocked(t)` (`0 ≤ EnvCocked ≤ 2n`), exact `+1` amortized step reduction (`T2A ≤ 2·W₂ + n ⟹ Greedy ≤ 6·OPT`), exact outer-envelope flip cancellation (`k + (1 - k) = 1`) matching `StairDrop_512` (`+510 → +1`), `Nested_512` (`+127 → +1`), and `BitReversal_1024` (`+9 → +1`), disjoint cocked directions, `8! = 40,320` exhaustive audit certificate, outer-plus-interior valley decomposition, and two `6×6` SOS certificates.
9. **`SymmetricValleyEnvelopePotential.lean` (14 theorems):**
   - Formalizes the symmetric valley-height envelope potential `Φ_Val(t) = 2·EnvCocked(t) + DistinctValEnvY(t)` (non-negativity, left/right mirror invariance, wide-shelf deposit cap `ΔDistinctValEnvY ≤ 2`, half-integer `cw = 4` telescoping `2·t2a - 8·w2 + ΔΦ_Val ≤ 3 ⟹ T2A ≤ 4·W₂ + (3/2)n`, the **`Greedy ≤ 13·OPT`** three-piece reduction, `n = 15` hidden-valley resolution, `n = 128` `cw = 4` separation over outer-only `EnvCocked`, `ValTorture_k64` collapse, and two `6×6` integer SOS certificates).

---

## 3. Exact Numerical Verification Summary (Pure Rust `-O`, Zero External Crates)

| Measurement | Scope | Verified Result |
| :--- | :--- | :--- |
| Soundness of 4-Angle Radon `IRB` (`OPT ≥ n + \|IRB\|/2`) | All `720` permutations of `n = 6` | `0 / 720` violations; strictly beats vertical-only on `687 / 720` (`95.4%`) |
| Seam-Free 3-Shift 4-Angle Radon + 3-Pass Peeling Capture | `35` rows (`n = 16 .. 256`) + evolved traps | **`100.00%`** on `31 / 35` rows (`BitRev_256: 2099/2099`, `Rand99_128: 687/687`) & `100.0%` on all evolved traps; `99.65%–99.70%` on last 4 random rows |
| Unconditional Piece #1 Burying (`T1 ≤ n - 1`) | All `5,040` `n = 7` perms + `n = 16 .. 512` + traps | **`0` violations** (`max T1 = n - 1` universally) |
| Column Z-Switch Law (`T2A(x) ≤ ColAlt(x)`) & Own-IRB | All `5,040` `n = 7` perms + `28` rows (`n = 16..128`) | **`0 / 5,040` violations**; `GrdOwnIRB == Extra` on `28 / 28` (`100.0%` pairwise independent) |
| Global Three-Grid & Funnel Ceilings | All `5,040` `n = 7` + `n = 16 .. 512` + `5,500+` muts | `T2A / W₃ ≤ 0.334 ≈ 1/3`; `Extra / W₃ ≤ 0.654 < 2/3`; `T2B / (n + W₂) ≤ 0.5065`; **`T2A - W₂ ≤ n`** (`0 / 5,040` viols, `-165` on `Rand99_512`, `+7` on `BitRev_512`, max adversarial `+0.8125n`) |
| Outer-Envelope Cocked Potential (`t₂A - 2w₂ + ΔEnvCocked ≤ 1`) | All `40,320` `n = 8` perms + `n = 16 .. 1024` + `13,000` muts | **`0 / 40,320` violations at `n = 8`**; `MAX = +1` across `5,000` `n = 16` muts, `Stair_512`, `Nested_512`, and `BitRev_64..1024`; `99.86%` (`9,986 / 10,000`) pass rate on random `n = 32` |
| Symmetric Valley-Height Potential (`2t₂A - 8w₂ + ΔΦ_Val ≤ 3`) | All `40,320` `n = 8` + `n = 15 .. 2,048` + `12,860` rand + `34,800+` muts | **`0` violations across every test run** (`MAX = +1.5` unscaled): `n15_Valley`, `BitRev_2048` (`+1.0`), `Stair_1024`, `Nested_1024`, `ValTorture_k64`, `0 / 12,860` random (`n ≤ 512`), `0` under direct `cw = 4` & `Env`-guided attacks (raw spikes `+34`; outer-only `EnvCocked` violates `cw = 4` at `n = 128`) |

---

## 4. Exact Scientific Scope and Honest Open Boundaries

**The Dynamic Optimality Conjecture remains OPEN.** Every verified theorem in this folder is strictly explicit about its hypotheses and remaining mathematical gaps:

1. **Piece #1 (`T1 ≤ n - 1`)** is unconditionally closed for all `n → ∞` (each input dot can be directly hit at most once before permanent burying in its column).
2. **Piece #2 (`T2B` — Same-Side Funnel Squeezes)** stays empirically under `0.51 · (n + W₂)` across all exhaustive, scaling, and adversarial tests, but an unconditional universal proof of `T2B = O(n + W₂)` for all `n → ∞` remains open.
3. **Piece #3 (`T2A` — Opposite-Side Z-Switches):**
   - `T2A - W₂ ≤ n` and `T2A ≤ W₃ / 3` held with zero violations across every exhaustive, scaling (`n ≤ 512`), and adversarial test.
   - The outer-envelope potential `EnvCocked(t)` achieves an exact `+1` amortized bound on `100%` of `8!` permutations, `StairDrop_512`, `Nested_512`, and `BitReversal_1024`, and `99.86%` of random `n = 32` permutations—**but** hits an explicit `0.14%` obstruction from **interior-valley wall shadowing** (`n = 15` minimum counterexample, and a `cw = 4` violation at `n = 128`).
   - Coupling `EnvCocked(t)` with symmetric distinct local-valley heights (`Φ_Val(t) = 2·EnvCocked(t) + DistinctValEnvY(t)`) resolves the `n = 15` valley counterexample and `ValTorture_k64`, caps wide horizontal shelf deposits at `ΔDistinctValEnvY ≤ +2`, and achieves **`0` violations at `cw = 4`** (`2·t₂A - 8·w₂ + ΔΦ_Val ≤ 3`) across all `8!` permutations, `BitRev_2048`, `12,860` random permutations (`n ≤ 512`), and `34,800+` direct adversarial mutations (while honestly noting crafted `cw = 3` witnesses exist at `n = 32, 64`).
   - **Next Open Frontier:** Proving the `cw = 4` row inequality `2·t₂A(t) - 8·w₂(t) + ΔΦ_Val(t) ≤ 3` unconditionally for all `n → ∞` (or identifying any deeper nested-valley counterexample at larger `n`), and closing the formal universal proof of Piece #2 (`T2B = O(n + W₂)`).
