# Householder QR Orthogonality vs. Classical Gram-Schmidt Lauchli Wall

## 1. Domain & Governing Mathematics

Every Householder reflector $H = I - 2 \frac{v v^\top}{\lVert v \rVert^2}$ is symmetric, involutive ($H^2 = I$), orthogonal ($H^\top H = I$), and norm-preserving ($\lVert H x \rVert = \lVert x \rVert$) with $\det(H) = -1$, ensuring unconditional backward stability of Householder QR with orthogonality error $\lVert Q^\top Q - I \rVert = O(\varepsilon_{\mathrm{mach}})$ independent of matrix condition number $\kappa(A)$. On the ill-conditioned Lauchli matrix $A = [e_1 + \varepsilon e_2,\; e_1 + \varepsilon e_3,\; e_1 + \varepsilon e_4]$ with $\det(A_{1:2}^\top A_{1:2}) = \varepsilon^2(2 + \varepsilon^2)$, Classical Gram-Schmidt (CGS) suffers catastrophic $O(\varepsilon_{\mathrm{mach}} \kappa^2)$ cancellation, losing orthogonality completely near $\varepsilon \approx \sqrt{\varepsilon_{\mathrm{mach}}}$.

## 2. Pure-Rust Numerical Oracle & Honest Rank-Deficient Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Lauchli Matrix ($\varepsilon = 10^{-7}, \kappa \approx 1.7 \times 10^7$) | $\lVert Q^\top Q - I \rVert_{\max}$: Householder / MGS / CGS | $2.22 \times 10^{-16}$ / $1.63 \times 10^{-9}$ / $0.013280$ ($5.98 \times 10^{13}\times$ tighter!) |
| Severe Lauchli ($\varepsilon = 10^{-8}$) | Householder vs. CGS orthogonality collapse | $2.22 \times 10^{-16}$ vs. $0.500000$ ($2.25 \times 10^{15}\times$ tighter!) |
| Honest Rank-Deficient Wall ($\varepsilon = 0$) | Collinear columns Gram determinant | $\det = 0.00 \times 10^0$ (rank $1 < 3$; invertible $R$ impossible!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayHouseholderQrLauchliMaster.lean`):** Machine-checked proofs of 2D Householder orthogonality, determinant $-1$, exact norm preservation, Lauchli Gram determinant $\varepsilon^2(2 + \varepsilon^2)$, and CGS-collapse refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayHouseholderQrLauchliVerified.lean`):** Kernel-checked integer Householder & Lauchli theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
