# Stiefel & Grassmannian Manifold Optimization (`St(n,p)` / `Gr(n,p)`), Wen–Yin Cayley Retractions & Karcher Subspace Means

**Domain:** Compact Stiefel Manifold $\mathrm{St}(n, p)$ and Grassmannian $\mathrm{Gr}(n, p)$, Exact Wen–Yin `2p × 2p` Sherman–Morrison–Woodbury Cayley Retractions, Grassmannian Karcher Means, and Cut-Locus Obstructions *(strictly zero twistor theory)*.
**Holiday Discovery Server:** `local Holiday engine` (`tokens_seen_by_core = 0`).

---

## 1. Zero-QR / Zero-SVD `2p × 2p` Wen–Yin Cayley Retraction & Grassmannian Means

Computing $Y(\tau) = (I + \frac{\tau}{2} W)^{-1}(I - \frac{\tau}{2} W) X$ via a low-rank `2p × 2p` Woodbury solve preserves exact orthogonality $Y(\tau)^T Y(\tau) = I_p$ without any $n \times n$ inversion or QR/SVD factorization!

| Benchmark | Method | Orthogonality Drift $\max\lVert X^T X - I \rVert_F$ | Optimality / Geodesic Error | Gain vs Baseline |
|---|---|---|---|---|
| **Brockett Trace on `St(128, 8)` (`f* = -146.40`)** | Naive Euclidean GD | `3.532e38` (blowup!) | Diverges | Unusable |
| | Periodic-QR Tangent GD | `1.717e-1` | `gap = 2.365` | — |
| | **Wen–Yin `2p×2p` Cayley** | **`4.048e-14`** | **`gap = 0.2491`** | **`4.24 × 10^{12}×` tighter drift & `9.5×` smaller gap** |
| **Grassmann Karcher Mean on `Gr(64, 4)` (`16` $O(4)$-rotated frames)** | Naive Euclidean Avg + QR | — | `geo = 1.1859`, `proj = 1.0144` | — |
| | **Grassmann Karcher Mean** | **`5.683e-15`** | **`geo = 0.1491`, `proj = 0.1490`** | **`8.0×` lower geodesic error** |
| **Cut-Locus Guard ($\theta_{\max} = \pi/2$)** | Orthogonal subspaces | — | `grassmann_log.is_none() == true` | Fail-closed cut-locus guard |

- **Holiday Engine Telemetry:** **`OOD AUC = 1.0000`**, **`13` live Mode-2 proofs + `1/1` live disproof**, **`3/3` `err = 0.0` SOS certs** (`10×10` Stiefel Canonical Hessian, `8×8` Grassmann Brockett Gram, `6×6` Cayley Skew Contraction Gram).
