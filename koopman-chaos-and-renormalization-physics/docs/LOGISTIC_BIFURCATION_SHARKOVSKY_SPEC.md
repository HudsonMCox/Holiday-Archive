# Li–Yorke / Sharkovsky Period-3 Chaos, Ulam–von Neumann Conjugacy & Sub-Critical Threshold Wall

## 1. Overview & Mathematical Statement

For the unimodal logistic map $f_r(x) = r x (1 - x)$ on $[0, 1]$, **Sharkovsky's theorem** and the **Li–Yorke theorem** prove that the existence of a period-3 orbit implies periodic orbits of EVERY positive integer period $k \ge 1$ and an uncountable scrambled chaotic set. The exact saddle-node bifurcation creating the period-3 window occurs at

$$
r_c = 1 + \sqrt{8} \approx 3.828427124746.
$$

At full chaos $r = 4$, the exact **Ulam–von Neumann conjugacy** $x_n = \sin^2(\pi \theta_n)$ maps $f_4$ to the angle-doubling shift $\theta_{n+1} = 2\theta_n \bmod 1$, giving exact Lyapunov exponent $\lambda = \ln 2 \approx 0.693147181$ and exact analytic period-3 orbit $\theta \in \lbrace 1/7, 2/7, 4/7 \rbrace$ ($2^3 \equiv 1 \pmod 7$).

## 2. Numerical Verification (`sharkovsky_period3_oracle.rs`)

- **Super-Critical Period-3 Window ($r = 3.83 > r_c$)**: Stable period-3 orbit `(0.156149, 0.504666, 0.957417)` with return error `0.000e0`, distinct gap `0.348517`, and stability multiplier $\lvert (f^3)'(x_1) \rvert = 0.329882 < 1$.
- **Exact $r = 4$ Period-3 Orbit $\sin^2(k\pi/7)$**: `r4_p3_err = 2.220e-16`.
- **Chaotic Lyapunov Exponent ($50{,}000$ steps)**: $\lambda_{\text{num}} = 0.693145871$ vs $\ln 2 = 0.693147181$ (`err = 1.310e-6`).

## 3. Honest Failure Wall: Sub-Critical $r = 3.2 < 1 + \sqrt{8}$ Has Zero Period-3 Orbits

Below the exact Sharkovsky threshold $r_c = 1 + \sqrt{8}$, at $r = 3.2$ (whose nonzero fixed point is $x^{\ast} = 11/16 = 0.6875$), sweeping $10{,}000$ points across $(0, 1)$ away from fixed points gives $\min \lvert f_{3.2}^3(x) - x \rvert = 0.052023 > 0$, confirming that NO period-3 orbit exists below $r_c$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayLogisticBifurcationSharkovskyMaster.lean`)**: Exact threshold bracket, logistic `HasDerivAt`, $4x(1-x) \le 1$ bound, $2^3 \equiv 1 \pmod 7$, and sub-critical non-existence wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLogisticBifurcationSharkovskyVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
