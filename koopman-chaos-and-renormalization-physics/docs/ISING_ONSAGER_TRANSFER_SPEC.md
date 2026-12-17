# 1D Ising Transfer Matrix, Exact Onsager 2D Critical Point & 1D Wall

## 1. Domain & Governing Mathematics

For the zero-field 1D Ising ring of $N$ spins at inverse coupling $K = \beta J$, the $2 \times 2$ transfer matrix $`T = \begin{pmatrix} e^K & e^{-K} \\ e^{-K} & e^K \end{pmatrix}`$ has exact eigenvalues $\lambda_+ = 2 \cosh K$ and $\lambda_- = 2 \sinh K$, yielding the exact partition function and spin correlation:

$$
Z_N = \lambda_+^N + \lambda_-^N, \qquad \langle s_0 s_r \rangle = \frac{\lambda_+^{N-r} \lambda_-^r + \lambda_-^{N-r} \lambda_+^r}{Z_N}.
$$

Because $\lambda_- / \lambda_+ = \tanh K < 1$ strictly for every finite $K > 0$, the 1D correlation length $\xi = -1 / \ln(\tanh K)$ remains finite at all positive temperatures $T > 0$ (no 1D ferromagnetic phase transition). By contrast, on the 2D square lattice, Kramers-Wannier self-duality and Onsager's exact solution locate the exact critical transition at $\sinh(2 K_c) = 1$, i.e., $K_c = \frac{1}{2}\ln(1 + \sqrt{2})$ and $T_c = 2.269185$---far below the naive mean-field prediction $T_c^{\mathrm{MF}} = 4.0$.

## 2. Pure-Rust Numerical Oracle & Honest 1D No-Phase-Transition Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| 1D Ising $N = 16$ (all $65{,}536$ states vs. Transfer Matrix) | $Z$ rel err / $\langle s_0 s_1 \rangle$ err / $\langle s_0 s_4 \rangle$ err | $8.69 \times 10^{-13}$ / $5.99 \times 10^{-13}$ / $1.77 \times 10^{-13}$ |
| Exact Onsager 2D Critical Point | $K_c, T_c$, $\lvert \sinh(2 K_c) - 1 \rvert$ vs. Mean-Field | $K_c = 0.440687, T_c = 2.269185$ (err $1.11 \times 10^{-16}$); MF off by $+76.27\%$ |
| Honest 1D No-Phase-Transition Wall ($K = 2.0$) | Spectral ratio $\lambda_- / \lambda_+ = \tanh(2)$ & $\xi$ | $0.964028 < 1$ strictly ($\xi = 27.30 < \infty$; no $T > 0$ order!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayIsingOnsagerTransferMaster.lean`):** Machine-checked proofs of transfer-matrix trace/determinant, hyperbolic identity $\cosh^2 - \sinh^2 = 1$, silver-ratio Kramers-Wannier identity, strict 1D spectral gap, and mean-field refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayIsingOnsagerTransferVerified.lean`):** Kernel-checked integer Ising & Onsager theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
