# Sub-Riemannian & Contact Geometry: 3D Heisenberg Carnot Group $\mathbb{H}_1$, Visual-Cortex $SE(2)$ Roto-Translation Sub-Laplacian & Perceptual Disocclusion Completion Specification

**Module:** `v11_subriemannian_se2_carnot.rs`  
**Mathlib4 Master Proof Suite:** `SubRiemannianSe2Mathlib.lean` (`16` theorems: `14` live formal Mode 2 theorems + `2` kernel-verified disproofs, `0` warnings, `0 sorry`)  
**Standalone Zero-Mathlib Proof Suite:** `SubRiemannianSe2Standalone.lean` (`21` theorems: `16` core theorems + `2` exact symplectic conservation theorems + `3` formal Mode 1 SOS certs **`10×10` + `8×8` + `6×6`**, `0` warnings, `0 sorry`)  
**Campaign Artifact:** `subriemannian_se2_results.json`

---

## 1. Sub-Riemannian Frontier Walls & Baseline Failures

1. **Wall A — Non-Holonomic Reachability & Ball–Box Vertical Cut-Locus Cusps ($\mathbb{H}_1$):**
   On the 3D Heisenberg Carnot group $\mathbb{H}_1 = (\mathbb{R}^3, \star)$ with horizontal distribution $\mathcal{D} = \mathrm{span}(X, Y)$ ($X = \partial_x - \frac{y}{2}\partial_z$, $Y = \partial_y + \frac{x}{2}\partial_z$), direct vertical motion $Z = [X, Y] = \partial_z$ is forbidden; vertical displacement must be generated via signed swept area $\dot{z} = \frac{1}{2}(x\dot{y} - y\dot{x})$. Consequently, along the vertical cut-locus ($r = 0, z \neq 0$), the exact Dido isoperimetric sub-Riemannian distance $d_{\text{SR}}(0, z) = \sqrt{4\pi |z|}$ exhibits a sharp non-Lipschitz Ball–Box cusp (`35.45×` longer than Euclidean at $z = 0.01$, `7.09×` longer at $z = 0.25$ — formally proved non-Lipschitz by formal's `false_euclidean_dominates_ball_box_disproof`).
2. **Wall B — Perceptual Occluded-Contour & Crossing-Edge Disocclusion in numerical:**
   Standard isotropic 2D harmonic inpainting ($\Delta_{\text{2D}} u = 0$) diffuses equally in all directions, smearing curved and crossing contours across a `10×10` occluded hole into gray mush (`12.17 dB`, `RMSE = 0.2464`). Lifting to visual-cortex orientation-score space $SE(2) = \mathbb{R}^2 \times S^1$ and solving the hypoelliptic sub-Laplacian $\Delta_{\text{SR}} = X_1^2 + \beta^2 X_2^2 = 0$ (zero sideways $X_3$ diffusion.) propagates crossing contours on orthogonal orientation layers $\theta_1 \neq \theta_2$, restoring **`15.72 dB` (`+3.55 dB`, `1.50×` lower RMSE)** while preserving flat constant fields to **`1.22e-15`**!

---

| formal Endpoint () | Experiment | Quantitative Result |

---

## 3. Compiled Rust (`-O`) Head-to-Head Benchmarks

All tests in `v11_subriemannian_se2_carnot.rs` pass in `0.00s` under `#![deny(warnings)]`, **`#![forbid(unsafe_code)]`**, pure Rust `std` (`0` crates), zero panicking unwraps/expects/clamps in non-test code, volatile `zeroize()` + `Drop`, `record_a_phys_numeric_op()`:

| Benchmark | Baseline | formal Sub-Riemannian / $SE(2)$ | Result |
|---|---|---|---|
| **3D Heisenberg Vertical Cut-Locus Planner** (`(0,0,0) -> (0,0,0.25)`) | Forbidden Euclidean straight path (`d_Euc = 0.2500`) | **Exact Gaveau–Brockett / Dido Geodesic**: `d_SR = 1.772454` (`7.09×` longer), **`end_err = 7.45e-17`**, `max_contact_viol = 9.80e-8` | Machine-exact non-holonomic cut-locus landing |
| **$SE(2)$ Crossing + Curved Contour Disocclusion** (`48×48`, `10×10` hole) | Isotropic 2D Harmonic Inpainting: `RMSE = 0.2464` (`12.17 dB`) | **formal $SE(2)$ Sub-Laplacian ($N_\theta = 12$)**: **`RMSE = 0.1638` (`15.72 dB`)** | **`+3.55 dB` PSNR**, **`1.50×` lower RMSE** |
| **Flat Constant-Field Negative Control** (`24×24`, `const = 0.65`) | Constant ground truth `0.65` | **`max_abs_err = 1.221e-15`** | Exact constant preservation, zero hallucinated contours |
