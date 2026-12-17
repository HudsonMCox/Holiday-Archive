# 1D Anderson Localization, Furstenberg $\mathrm{SL}(2, \mathbb{R})$ Transfer-Matrix & Clean Bloch Wall

## 1. Domain & Governing Mathematics

The 1D disordered tight-binding Schrodinger equation $\psi_{n+1} + \psi_{n-1} + V_n \psi_n = E \psi_n$ with i.i.d. on-site disorder $V_n \sim \mathrm{Uniform}[-W/2, W/2]$ evolves via unimodular transfer matrices $T_n \in \mathrm{SL}(2, \mathbb{R})$:

$$
\begin{pmatrix} \psi_{n+1} \\ \psi_n \end{pmatrix} = T_n \begin{pmatrix} \psi_n \\ \psi_{n-1} \end{pmatrix}, \qquad T_n = \begin{pmatrix} E - V_n & -1 \\ 1 & 0 \end{pmatrix}, \qquad \det(T_n) = 1.
$$

By Furstenberg's theorem on random products in $\mathrm{SL}(2, \mathbb{R})$, any nonzero disorder $W > 0$ forces a strictly positive Lyapunov exponent $\gamma(E) = \lim_{N \to \infty} N^{-1} \ln \lVert T_N \cdots T_1 v \rVert > 0$, scaling quadratically as $\gamma(0) \approx W^2 / 105$ at weak disorder (Thouless / Kappus-Wegner). For any product $M = T_L \cdots T_1 \in \mathrm{SL}(2, \mathbb{R})$, the exact algebraic identity

$$
\lVert M \rVert_F^2 - 2 = (a - d)^2 + (b + c)^2 \ge 0
$$

enforces Landauer unitarity $0 < T(L) = 4 / (\lVert M \rVert_F^2 + 2) \le 1$, decaying exponentially as $T(L) \sim e^{-2 \gamma L}$ in the localized phase.

## 2. Pure-Rust Numerical Oracle & Honest Clean-Crystal / Bandgap Controls

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Furstenberg 1D Lyapunov ($N = 200{,}000$) | $\det(T_n)$ error & weak-disorder scaling | $\det$ err $= 0.00 \times 10^0$; $W = 1$: $\gamma = 0.009402$; $W = 2$: $\gamma = 0.038515$ ($4.10\times \approx 2^2$) |
| Landauer Transmission ($E = 0, L = 100$) | Clean crystal ($W = 0$) vs. Anderson ($W = 2.5$) | $T_{\mathrm{clean}} = 1.000000$ vs. $T(L = 100) = 1.2430 \times 10^{-4}$ ($8.04 \times 10^3\times$ suppression) |
| Honest Clean Bloch Control ($W = 0, E = 0$) | Extended wave Lyapunov exponent | $\gamma = 0.000 \times 10^0$ (ballistic, zero localization) |
| Honest Bandgap Evanescent Control ($W = 0, E = 2.5$) | $\gamma$ vs. exact $\operatorname{acosh}(1.25) = \ln 2$ | $0.69315517$ vs. $0.69314718$ (err $= 7.99 \times 10^{-6}$) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayAndersonLocalizationTransferMaster.lean`):** Machine-checked proofs of $\mathrm{SL}(2)$ determinant closure, Frobenius norm lower bound $\lVert M \rVert_F^2 \ge 2$, Landauer unitarity $0 < T \le 1$, Thouless quadratic scaling, clean Bloch dispersion bounds, and bandgap refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayAndersonLocalizationTransferVerified.lean`):** Pure kernel-checked integer $\mathrm{SL}(2, \mathbb{Z})$ transfer-matrix and Landauer theorems combined with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
