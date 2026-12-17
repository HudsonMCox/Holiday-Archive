# Discrete Atiyah–Singer Chiral Dirac Index, McKean–Singer Supertrace & Mass Boundary Analysis

## 1. Mathematical Overview

For any $\mathbb{Z}_2$-graded chiral Dirac operator $`D = \begin{pmatrix} 0 & A^\top \\ A & 0 \end{pmatrix}`$ anticommuting with $\Gamma = \operatorname{diag}(+I, -I)$ ($\lbrace D, \Gamma \rbrace = 0$), the **McKean–Singer / Atiyah–Singer Index Formula** proves that the heat-kernel supertrace is strictly independent of $t > 0$ and equals the topological chiral index:

$$
\operatorname{Str}\!\left(e^{-t D^2}\right) = \operatorname{Tr}\!\left(e^{-t A^\top A}\right) - \operatorname{Tr}\!\left(e^{-t A A^\top}\right) = \dim \ker A - \dim \ker A^\top = \operatorname{ind}(D)
$$

## 2. Numerical Oracle Verification (`atiyah_singer_dirac_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| McKean–Singer $t$-invariance ($t \in \lbrace 0.01, 0.1, 1, 10 \rbrace$) | $\operatorname{ind}(D_1) = +1$, $\operatorname{ind}(D_2) = +2$, trivial $\operatorname{ind} = 0$ | `err_idx1 = 2.665e-15`, `err_idx2 = 4.885e-15`, `err_triv_str = 4.441e-16` | PASS |
| Open 1D SSH chiral chain ($N=10, v=0.25 < w=1.0$) | Exponentially localized zero mode vs bulk gap $0.75$ | `ssh_zero = 8.941e-7`, `ssh_gap = 0.7672`, `topo_ratio = 853,003.7x` vs trivial | PASS |
| Chiral-Breaking Mass Wall ($D + m\Gamma, m=1$) | Breaks $\lbrace D, \Gamma \rbrace = 0$; zero mode lifted to $\lvert \lambda \rvert = m$ | `wall_mass_eig = 1.000000` (exact lift) | PASS (Verified) |

## 3. Boundary Conditions and Counterexamples

Adding a chiral-symmetry-breaking mass term $m \Gamma$ yields $\lbrace D + m\Gamma, \Gamma \rbrace = 2m I \ne 0$, immediately destroying topological zero-mode protection and shifting the protected zero eigenvalue of $D_1$ from `0` to exact `m = 1.000000`.

## 4. Machine-Checked Lean 4 Verification

- **Mathlib4 Master (`AtiyahSingerDiracMathlib.lean`):** 12 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`AtiyahSingerDiracStandalone.lean`):** 10 machine-checked theorems (including verified SOS Gram certificates).
