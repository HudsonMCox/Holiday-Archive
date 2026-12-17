# Haar Multiresolution Analysis (MRA) Wavelet Unitarity, Step Sparsity & 1-Vanishing-Moment Boundary Analysis

## 1. Domain & Frontier Problem
The Haar wavelet basis generates the foundational orthogonal multiresolution analysis $V_0 \subset V_1 \subset \dots \subset L^2([0,1])$ via the $2$-tap orthonormal quadrature mirror filter pair $(h, g) = (\frac{1}{\sqrt{2}}(1, 1), \frac{1}{\sqrt{2}}(1, -1))$. Every $N = 2^J$-sample signal satisfies exact Parseval energy conservation and perfect $O(N)$ reconstruction, while piecewise-constant step discontinuities compress to at most $J + 1 = \log_2 N + 1$ nonzero coefficients. However, the Haar mother wavelet possesses only $p = 1$ vanishing moment ($\int_0^1 \psi(t)\,dt = 0$ but $\int_0^1 t\psi(t)\,dt = -1/4 \ne 0$), creating a sharp approximation wall on smooth polynomials such as $f(t) = t^2$.

## 2. Exact Pure-Rust Numerical Oracle (`haar_wavelet_mra_oracle.rs`)
- **Parseval Energy Unitarity & Exact Reconstruction ($N = 64$):** $E_{\mathrm{in}} = E_{\mathrm{wav}} = 314.132805749914$ (`err = 3.979e-13`), inverse FWT reconstruction `err = 3.997e-15`.
- **Piecewise-Constant Sparsity & Vanishing Constant Details:** A step jump at index $21$ has exactly `7 / 64` ($\le \log_2 64 + 1 = 7$) nonzero Haar coefficients, and constant signals have `const_detail_max = 0.000e0`.
- **boundary counterexample ($1$-Vanishing-Moment Staircase Floor):** Exact first moment $\int_0^1 t\psi(t)\,dt = 1/8 - 3/8 = -1/4 \ne 0$; keeping the $8$ coarsest Haar terms on $f(t) = t^2$ yields a persistent staircase RMS error of `0.041274` ($> 0.035$).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HaarMultiresolutionWaveletMathlib.lean`):** 12 machine-checked theorems covering $2$-point and $4$-point Parseval unitarity, inner-product preservation, perfect QMF inversion, dyadic subspace splitting, and the $-1/4$ first-moment boundary counterexample (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HaarMultiresolutionWaveletStandalone.lean`):** 18 theorems (15 algebraic invariants + 3 SOS PSD certificates).
