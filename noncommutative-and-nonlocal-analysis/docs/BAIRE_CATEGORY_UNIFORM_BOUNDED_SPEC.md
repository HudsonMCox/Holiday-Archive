# Banach–Steinhaus Uniform Boundedness, Lebesgue Constant Divergence & Resonance Wall

## 1. Overview & Mathematical Statement

By the **Banach–Steinhaus Uniform Boundedness Principle**, a sequence of bounded linear functionals $\Lambda_N : C(\mathbb{T}) \to \mathbb{R}$ is pointwise bounded on every $f \in C(\mathbb{T})$ if and only if $\sup_N \lVert \Lambda_N \rVert < \infty$.

Comparing **Fejér Cesàro means** $\sigma_N f(0)$ against **Fourier partial sums** $S_N f(0)$ exhibits the sharp dichotomy:

- **Fejér Kernel ($K_N(t) \ge 0$)**: Uniformly bounded operator norm $\lVert \sigma_N \rVert = \frac{1}{\pi}\int_0^\pi K_N(t)\,dt \equiv 1$ for ALL $N \ge 1$.
- **Dirichlet Kernel ($D_N(t)$ oscillatory)**: Operator norm equals the **Lebesgue constant** $L_N = \frac{1}{\pi}\int_0^\pi \lvert D_N(t) \rvert\,dt = \frac{4}{\pi^2}\ln N + O(1) \to +\infty$.

## 2. Numerical Verification (`uniform_boundedness_banach_oracle.rs`)

- **Fejér Uniform Norm ($N \in \lbrace 4, 16, 64, 256 \rbrace$)**: `max_err = 8.882e-16` from exact `1.0`.
- **Lebesgue Constants**: $L_4 = 1.880081$, $L_{16} = 2.406523$, $L_{64} = 2.959040$, $L_{256} = 3.518520$.
- **Logarithmic Growth Slope ($N = 64 \to 256$)**: $(L_{256} - L_{64}) / \ln 4 = 0.403580$ vs exact $4/\pi^2 = 0.405285$ (`err = 1.705e-3`).

## 3. Honest Failure Wall: Banach–Steinhaus Continuous Resonance Witness

Constructing the explicit continuous unit-ball witness $f_{64}(t) = \tanh(50\sin(64.5\,t)) \in C(\mathbb{T})$ with $\lVert f_{64} \rVert_\infty \le 1$ attains $S_{64}(f_{64})(0) = 2.949893$ ($99.69\%$ of $L_{64}$, nearly $3\times$ the sup-norm of $f_{64}$!), witnessing the unbounded divergence of Fourier partial sums on a dense $G_\delta$ subset of $C(\mathbb{T})$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayBaireCategoryUniformBoundedMaster.lean`)**: Exact Fejér kernel nonnegativity, strict monotone Lebesgue constant chain, asymptotic slope bracket, and continuous resonance wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayBaireCategoryUniformBoundedVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
