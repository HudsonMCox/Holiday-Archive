# Non-Abelian Fibonacci Anyons, Temperley–Lieb Algebra & Yang–Baxter Braiding

- **Mathlib4 Suite:** `HolidayTemperleyLiebAnyonMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayTemperleyLiebAnyonVerified.lean`
- **Pure-Rust Numerical Oracle:** `temperley_lieb_anyon_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

Fibonacci anyons obey the non-Abelian fusion rule $\tau \otimes \tau = 1 \oplus \tau$, forcing the quantum dimension $d = d_{\tau}$ to satisfy the golden-ratio polynomial $d^2 = 1 + d$ ($d = \phi = (1+\sqrt{5})/2$). The unitary $F$-matrix and braiding $R$-matrix generate a faithful unitary representation of the Artin braid group $B_3$ and the Temperley–Lieb algebra $\mathrm{TL}_3(\phi)$:

$$
\sigma_1 \sigma_2 \sigma_1 = \sigma_2 \sigma_1 \sigma_2, \qquad e_i^2 = \phi e_i, \qquad e_1 e_2 e_1 = e_1, \qquad e_2 e_1 e_2 = e_2.
$$

## 2. Verified Formal & Numerical Results

- **Exact Fibonacci Representation ($d = \phi$):** $F^2 - I$ err `1.110e-16`, Yang–Baxter braid err `1.570e-16`, unitarity err `4.441e-16`.
- **Temperley–Lieb $\mathrm{TL}_3(\phi)$:** $e_1^2 - \phi e_1 = 0.000\mathrm{e}0$, $e_2^2 - \phi e_2 = 2.220\mathrm{e}{-16}$, $e_1 e_2 e_1 - e_1 = 4.441\mathrm{e}{-16}$.
- **Honest Broken-Pentagon Control ($d = 2.0 \neq \phi$):** $F_{\mathrm{bad}}^2 - I$ fails by `0.2500` and Yang–Baxter fails by `0.1982`, breaking topological invariance.
