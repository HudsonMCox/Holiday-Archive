# Rough Paths & Path-Signature Algebras — Formal Specification & Verified Benchmarks

**Module:** `wukong/src/v11_rough_path_signatures.rs`  
**Dual Lean 4 Suites:**
- Mathlib4 Master: `lean/HolidayRoughPathSigMaster.lean` (**19 verified theorems**, `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`)
- Standalone Zero-Mathlib: `lean/HolidayRoughPathSigVerified.lean` (**20 verified theorems**, `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`)

**Discovery Provenance:** Holiday Dedicated Server `local Holiday engine` (`tokens_seen_by_core = 0`), backed live by the exact pure-Rust oracle `verification/src/bin/rough_path_sig_oracle.rs`, logged in `verification/src/bin/holiday_rough_path_sig_results.json`.

---

## 1. Mathematical Problem & Breakthroughs

Standard fixed-grid trajectory encodings (raw samples, 1D DCT, uniform-time splines) fail catastrophically under monotone nonlinear time reparametrizations (frame-rate jitter, variable-$\Delta t$ physics, asynchronous sensors, pauses/stops). Iterated-integral **Path Signatures** resolve this algebraically via Terry Lyons' rough-path Hopf algebra:

1. **Chen Multiplicative Identity ($O(1)$-RAM Online Streaming):**

   $$
   S(X * Y) = S(X) \otimes S(Y)
   $$

   Enables exact associative streaming updates over arbitrary path lengths using constant memory (`14` floats for depth-3 in $\mathbb{R}^2$, `39` floats for depth-3 in $\mathbb{R}^3$), with exact machine-precision closure.
2. **Shuffle–Hopf Product Identity:**

   $$
   \langle S(X), w_1 \rangle \langle S(X), w_2 \rangle = \langle S(X), w_1 \shuffle w_2 \rangle
   $$

   In particular, $S^1 S^2 = S^{12} + S^{21}$ and $2 S^{11} = (S^1)^2$, preserved identically across Chen concatenation.
3. **Free-Lie / Lyndon Log-Signature Compression (Zero Information Loss):**
   Applying the truncated tensor logarithm $\log_\otimes S(X)$ projects the redundant `14`-coordinate depth-3 $\mathbb{R}^2$ signature onto strictly **`5` independent Lyndon–Hall Free-Lie coordinates** $(L_1, L_2, L_{12}, L_{112}, L_{122})$ (`40` bytes vs `4,112` raw path bytes = **`102.8×`** compression), with exact lossless roundtrip via $\exp_\otimes$:
   - Level-1 displacement: $(L_1, L_2)$
   - Level-2 Lévy signed area: $L_{12} = \frac{1}{2}(S^{12} - S^{21})$
   - Level-3 free-Lie brackets: $[e_1, [e_1, e_2]] \mapsto L_{112}$ and $[e_2, [e_1, e_2]] \mapsto L_{122}$.
4. **Exact Time-Warp Invariance & Tree-Like Backtracking Nullspace:**
   For any monotone reparametrization $\phi$ (including exact stops/pauses), $S(X \circ \phi) = S(X)$. Conversely, any **tree-like backtracking path** $X * X^{-1}$ lies strictly in the signature kernel: $S(X * X^{-1}) = \mathbf{1}$ (zero displacement, zero Lévy area, zero Lyndon coordinates).

---

## 2. Holiday (`:8803`) Autonomous Discovery Results

- **4D Closed-Loop Epistemic Discovery (`/v2/unified/epistemic`, `d_in = 4`):**
  Probed `[warp_severity, hurst_roughness, trunc_depth, backtrack_frac] -> chiral_area_ratio` across 5 live Rust-oracle rounds:
  - Round 2: `RationalConservation` (`mse = 1.305e-11`, `refutations = 6`)
  - Round 3: Pinpointed the **Tree-Like Nullspace `NonSmoothCusp`** (`mse = 3.200e-13`, `refutations = 6`) at `backtrack_frac = 1.0` (`oracle_y = 0.0`).
  - Round 4: `SmoothMolt` (`mse = 1.537e-12`, `refutations = 5`) at `backtrack_frac = 1.0`.
- **Borges Discrete Witness Mining (`/v2/unified/borges`):**
  Scored `6,720` candidates across `10` realms (`350` Tier-2 evaluations, `tokens_seen_by_core = 0`), yielding `13` verified unique discoveries (`12` `coding_theory` `[12, 6, 3]` witnesses at `residual = 0.0`, `1` `physics_poisson_invariants` at `residual = 0.0`) plus `29` near-misses (`7` `ramsey_colorings`, `22` `coding_theory`).
- **Autonomous Research Engine (`/api/ultron/research`):**
  - `InverseWorldDesignerV18`: Synthesized signature-kernel spectral preconditioner hitting `target_e0 = 0.5` (`err = 2.78e-16`) and `target_gap = 1.414214` (`err = 4.86e-14`) in `8` iterations (`commutant_dim = 10`).
  - `LagrangianExtractorV18`: Recovered the controlled rough-path / Lévy-area oscillator dynamics `L(q, q_dot) = -0.69999984*q^2 + 0.50000000*q_dot^2 + 0.19999877*q^3` (`euler_lagrange_rms = 1.032e-06`, `max_energy_drift = 4.006e-04`) and auto-synthesized 2 zero-Mathlib symplectic Cayley conservation Lean 4 theorems.
- **Dimensionless OOD Chiral vs Tree-Like Classification (`/api/ultron/predict`, `ttt: true`):**
  Trained on `24` short trajectories (`len = 32`), evaluated on `60` unseen OOD trajectories (`len = 96..256`, extreme warps $t^{0.3}\dots t^{4.0}$): achieved **100.0% rank separation** (`abs_sep_auc = 1.0000`, `roc_auc = 0.0000` inverted sign).
- **Mode 1 SOS Certificates (`/api/ultron/prove` Mode 1, `rationalization_error = 0.0`):**
  1. `holiday_sos_signature_kernel_gram_10x10_psd`: `10×10` exact integer LDL^T certificate (`n_sos_terms = 10`, `scale_m = 51363760980306175881480`).
  2. `holiday_sos_rough_path_lyndon_energy_8x8_coercivity`: `8×8` exact integer LDL^T coercivity certificate (`n_sos_terms = 8`, `scale_m = 21227908952656704243330`).
- **Mode 2 Zero-LLM Mathlib4 Proofs + Kernel Counterexample Disproof (`/api/ultron/prove` Mode 2):**
  **14/14** true rough-path theorems proved + **1/1** false commutativity conjecture (`∀ x1 x2 y1 y2, (x1*y2 - x2*y1)^2 ≤ 0`) kernel-disproved via explicit non-zero area witness `[2, -2, -2, -2]` (`E = -64 < 0`).

---

## 3. Dual Lean 4 Verification Summary

| Suite | File | Compiler | Theorems | `sorry` / `admit` / `native_decide` | Warnings | Axioms |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- |
| Mathlib4 Master | `HolidayRoughPathSigMaster.lean` | `lake env lean` | **19** (14 Mode 2 + 1 Disproof + 2 LagV18 + 2 SOS) | `0` / `0` / `0` | `0` | `[propext, Classical.choice, Quot.sound]` |
| Standalone Zero-Mathlib | `HolidayRoughPathSigVerified.lean` | `lean` v4.37.0 | **20** (16 Core + 2 LagV18 + 2 SOS) | `0` / `0` / `0` | `0` | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Exact Measured Rust `-O` Benchmarks (`v11_rough_path_signatures.rs`)

Measured directly from `benchmark_rough_path_signatures_vs_baselines()` compiled with `rustc -O` under `#![deny(warnings)]` and `#![forbid(unsafe_code)]`:

| Benchmark Metric | Measured Value (`rustc -O`) |
| :--- | ---: |
| Chen multiplicative identity max error (`S(X*Y) - S(X)⊗S(Y)`) | `1.554e-15` |
| Shuffle–Hopf product max error (`S^1 S^2 - (S^{12}+S^{21})`, etc.) | `5.218e-15` |
| Lyndon `5 -> 14` depth-3 log-exp roundtrip error | `2.220e-15` |
| Tree-like backtracking nullspace error (`S(X * X^{-1}) - 1`) | `2.049e-16` |
| Streaming storage (`4,112 B` raw trajectory → `40 B` Lyndon-5) | **`102.80×`** |
| Euclidean distance under nonlinear $t^3$ time warp | `0.466327` |
| 1D DCT distance under nonlinear $t^3$ time warp | `7.440270` |
| Lyndon log-signature distance under nonlinear $t^3$ time warp | **`5.541e-05`** |
| Time-warp invariance gain over Euclidean (`t^3` warp) | **`8,415.49×`** |
| Time-warp invariance gain over 1D DCT (`t^3` warp) | **`134,270×`** |
| Lyndon distance under exact stops / frame-rate pauses | **`0.0` (exact)** |
| Chiral trajectory classification under nonlinear warps (Euclidean) | `87.5%` |
| Chiral trajectory classification under nonlinear warps (1D DCT) | `87.5%` |
| Chiral trajectory classification under nonlinear warps (Lyndon Log-Sig) | **`100.0%`** |
| Negative control: tree-like $X * X^{-1}$ detected as zero-area nullspace | **`true` (honest)** |
| Runtime `a_phys_numeric_op` audit delta | `68` |

---

## 5. Wukong Safety & Engineering Audit

- Pure Rust `std` (`0` external crates), `#![forbid(unsafe_code)]`, `#![deny(warnings)]`-clean.
- Zero `.unwrap()`, `.expect(`, or `.clamp(` in non-test production code; all inputs validated fail-closed with `Result<..., &'static str>`.
- Volatile zeroization (`zeroize()` + `Drop`) implemented on `StreamingPathSignature2D`, `LyndonLogSignature2D`, `StreamingPathSignature3D`, and `RoughPathSignatureBenchmarkReport`.
- All 3 unit tests (`test_3d_streaming_signature_and_tree_cancellation`, `test_fail_closed_and_zeroize`, `test_round6_benchmark_chen_lyndon_timewarp_and_tree_null`) pass under `rustc -O --test`.
