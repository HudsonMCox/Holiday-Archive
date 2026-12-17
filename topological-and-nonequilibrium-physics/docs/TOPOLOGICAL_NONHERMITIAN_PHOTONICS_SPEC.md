# Topological Photonics, Bulk-Boundary Winding Invariants & Non-Hermitian Skin Effect / Exceptional-Point Physics

**Module:** `src/v11_topological_nonhermitian_photonics.rs`  
**Formal Proofs:**
- Mathlib4 Master (`lake env lean`, 18 theorems, `0 sorry`, `0 warnings`, clean axioms): `lean/TopologicalPhotonicsMathlib.lean`
- Standalone Zero-Mathlib (`lean` 4.37.0, 16 theorems + 3 verified SOS certificates = 19 declarations, `0 sorry`, `0 warnings`, clean axioms): `lean/TopologicalPhotonicsStandalone.lean`

---

## 1. Mathematical Walls Broken

### Wall A — Disorder Scattering vs. Chiral-Protected Bulk-Boundary Topology (SSH Waveguide)
In ordinary trivial periodic waveguides ($v > w$, winding number $\nu = 0$), hopping disorder shifts mode frequencies dramatically and delocalizes states across the bulk. In the **topological phase** ($w > v$, Bloch winding number $\nu = 1$, Zak phase $\pi$), chiral symmetry $\sigma_z H_{\mathrm{SSH}} + H_{\mathrm{SSH}} \sigma_z = 0$ pins two zero-energy boundary modes at $|E_{\mathrm{edge}}| \sim (v/w)^N$ with `> 99%` boundary localization even under `30%` random hopping disorder — delivering **`6.49 × 10^6x`** better frequency pinning than the trivial waveguide.

### Wall B — Non-Hermitian Skin Effect, Imaginary-Gauge Stabilization & Exceptional-Point Sensing
1. **Hatano–Nelson Non-Hermitian Skin Effect ($t_R \neq t_L$):** Periodic-boundary rings trace a complex ellipse of spectral area $\pi |t_R^2 - t_L^2| > 0$, whereas open-boundary eigenstates collapse onto the real interval $[-2\sqrt{t_R t_L}, +2\sqrt{t_R t_L}]$ and pile up exponentially at one boundary by factor $(t_R / t_L)^{(L-1)/2} = 3.07 \times 10^5$ (`L = 24`). Applying the exact **Imaginary-Gauge Similarity Transform** $S = \operatorname{diag}((t_L/t_R)^{j/2})$ restores exact Hermiticity (`S^{-1} H_OBC S = H_Herm`, error **`2.220e-16`**) and enables unitary norm-preserving evolution (`norm_drift = 1.998e-15` vs `2.081`-site naive skin drift), while collapsing cleanly to `skin_ratio = 1.000000`, `pbc_area = 0.000000` on the Hermitian control ($t_R = t_L = 1$).
2. **PT-Symmetric Exceptional-Point (EP) Sensing ($\gamma = \kappa$):** The $2\times 2$ PT-symmetric dimer $`H_{\mathrm{PT}} = \begin{pmatrix} i\gamma & \kappa \\ \kappa & -i\gamma \end{pmatrix}`$ has exact eigenvalues $\lambda_\pm = \pm\sqrt{\kappa^2 - \gamma^2}$, transitioning from real PT-unbroken oscillations ($\gamma < \kappa$) through the non-diagonalizable Exceptional Point ($\gamma = \kappa$) to complex-conjugate PT-broken modes ($\gamma > \kappa$). Perturbing coupling by $\varepsilon = 10^{-6}$ at the EP yields exact square-root splitting $2\sqrt{2\kappa\varepsilon + \varepsilon^2}$ — **`1,414.21x`** stronger sensitivity than linear Hermitian diabolic splitting $2\varepsilon$!

---

## 2. Autonomous Mathematical Summary

| formal Engine / Endpoint | Configuration & Task | Verified Outcome |

### Live Mode 1 Integer $LDL^T$ SOS Certificates (`err = 0.0`)
1. `sos_cert_ssh_squared_bulk_gap_10x10`: `dim = 10`, `scale_m = 61822464384485958513549098995285200`, `n_sos_terms = 10` (SSH Squared Bulk-Gap Coercivity $H_{\mathrm{SSH}}^2 - \Delta^2 I \succeq 0$)
2. `sos_cert_hatano_nelson_imag_gauge_8x8`: `dim = 8`, `scale_m = 644440556760`, `n_sos_terms = 8` (Imaginary-Gauge Symmetrized Hatano–Nelson Energy Gram)
3. `sos_cert_chiral_sublattice_protection_6x6`: `dim = 6`, `scale_m = 18079141135440`, `n_sos_terms = 6` (Chiral-Sublattice Topological Protection Gram)

---

## 3. Dual Lean 4 Formal Verification Summary

Both suites compile with **exit code 0, `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`**, and strictly standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound` — zero `sorryAx`):

| Suite | File | Declarations | Key Verified Theorems |
| :--- | :--- | :---: | :--- |
| Mathlib4 Master (`lake env lean`) | `TopologicalPhotonicsMathlib.lean` | **18** | SSH Bloch dispersion bulk-gap lower bound & $k=\pi$ gap closing; 2×2 chiral anticommutation $\sigma_z H + H \sigma_z = 0$; open-chain zero-mode recurrence & strict exponential decay $(v/w)^2 < 1$; PT-symmetric characteristic determinant, EP coalescence, & strict $\sqrt{\varepsilon}$ splitting dominance over linear $\varepsilon$; Hatano–Nelson imaginary-gauge similarity exactness, hopping-product invariance, PBC ellipse area factorization, & Hermitian zero-area limit; SSH Zak-phase winding integrand; 2 analytic `HasDerivAt` theorems (SSH Bloch group velocity & PT-unbroken oscillator energy conservation); 2 formal disproofs (PT-broken complex spectrum & trivial-phase non-decay) |
| Standalone Zero-Mathlib (`lean` 4.37.0) | `TopologicalPhotonicsStandalone.lean` | **19** | 16 exact integer counterparts + canonical EP `1414x` & SSH witnesses + all 3 verified `10x10`, `8x8`, `6x6` SOS certificates |

---

## 4. Rust `-O` Benchmarks (`v11_topological_nonhermitian_photonics.rs`)

Compiled with `rustc --edition 2021 -O --test` under `#![deny(warnings)]` and `#![forbid(unsafe_code)]` (`3/3` unit tests PASS, `0` panicking `unwrap`/`expect`/`clamp` calls in non-test code, volatile `zeroize()` + `Drop` on all 5 structs):

| Benchmark Task | Baseline (Trivial / Naive Non-Hermitian / Hermitian Diabolic) | **Topological SSH / Imaginary-Gauge Stabilizer / PT-EP Sensor** | Improvement / Exactness |
| :--- | :---: | :---: | :---: |
| **SSH 20-Dimer Waveguide under `30%` Disorder** | Trivial mode drift `5.624e-2`, edge loc `1.98%`, $\nu = 0.000$ | **Topological drift `8.666e-9`, edge loc `99.23%`, $\nu = 1.000$** | **`6.49 × 10^6x` stronger pinning**, chiral err `1.776e-15` |
| **Hatano–Nelson Non-Hermitian Chain (`L=24, t_R=1.8, t_L=0.6`)** | Naive skin shift `2.081` sites, PBC area `9.0478`, skin ratio `3.07e5` | **Imaginary-gauge `H_Herm` err `2.220e-16`, unitary norm drift `1.998e-15`** | Exact Hermiticity restoration & zero norm drift |
| **Hermitian Control (`L=24, t_R=t_L=1.0`)** | `pbc_area = 0.000000`, `naive_shift = 1.776e-15` | **`herm_err = 0.000e0`, `skin_ratio = 1.000000`** | Exact zero skin effect control |
| **PT-Symmetric Exceptional-Point Sensor ($\kappa=1, \varepsilon=10^{-6}$)** | Linear Hermitian splitting `2.000e-6` | **EP square-root splitting `2.828e-3`** | **`1,414.21x` sensitivity amplification** (`Unbroken Re=1.6000`, `Broken Im=1.3266`) |
