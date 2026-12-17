# Tomita–Takesaki Modular Theory, KMS Thermal State, and Non-Faithful Pure State Boundary

## 1. Mathematical Overview

Given a faithful normal state $\omega(A) = \operatorname{tr}(\rho A)$ on a von Neumann algebra $\mathcal{M}$ ($\rho > 0$), **Tomita–Takesaki Modular Theory** defines the antilinear involution $S(A\Omega) = A^\ast\Omega$ with polar decomposition $S = J \Delta^{1/2}$, where $\Delta(X) = \rho X \rho^{-1}$. The modular automorphism group $\sigma_t(A) = \Delta^{it} A \Delta^{-it}$ uniquely satisfies the **KMS equilibrium condition** $\omega(A \sigma_{-i}(B)) = \omega(BA)$.

## 2. Numerical Verification (`tomita_takesaki_modular_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Faithful Gibbs state on $M_2(\mathbb{C})$ ($\beta = 1.1$) | $S(X) = J \Delta^{1/2}(X)$ across basis; $\operatorname{tr}(\rho A \rho B \rho^{-1}) = \operatorname{tr}(\rho B A)$ | `tomita_err = 2.78e-17`, `kms_err = 4.44e-16`, `non_tracial_gap = 0.1805` | PASS |
| Non-faithful pure state $\rho = \operatorname{diag}(1, 0)$ | Non-zero matrix $E_{01}$ annihilates $\rho^{1/2}$ ($E_{01}\rho^{1/2} = 0$); KMS fails with gap $1$ | `sep_annih = 0.000e0`, `pure_kms_gap = 1.0000` | PASS |

## 3. Boundary Conditions and Counterexamples

Faithfulness ($\ker \rho = \lbrace 0 \rbrace$) is strictly necessary for the Tomita operator $S$ to be well-defined and invertible: for a rank-1 pure state $\rho = \lvert 0 \rangle \langle 0 \rvert$, the non-zero operator $E_{01}$ satisfies $E_{01} \rho^{1/2} = 0$ while $E_{01}^\ast \rho^{1/2} \neq 0$, collapsing separation and breaking the KMS balance by unit gap.

## 4. Formal Verification Summary

- **Mathlib4 (`TomitaTakesakiModularMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`TomitaTakesakiModularStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
