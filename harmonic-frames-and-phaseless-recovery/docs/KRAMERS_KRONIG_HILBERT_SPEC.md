# Kramers–Kronig Causal Dispersion Relations, Hilbert Transform & Acausal Pre-Ringing Boundary Analysis

## Mathematical Formulation

Causality ($h(t) = 0$ for $t < 0$) forces the frequency-domain susceptibility $\chi(\omega) = \chi_1(\omega) + i \chi_2(\omega)$ to be analytic in the upper half-plane, locking its real dispersion and imaginary absorption via the **Kramers–Kronig (Hilbert transform) relations**:

$$
\chi_1(\omega) = \frac{2}{\pi} \,\mathcal{P}\!\int_0^\infty \frac{u\,\chi_2(u)}{u^2 - \omega^2}\,du, \qquad \chi_1(0) = \frac{2}{\pi}\int_0^\infty \frac{\chi_2(u)}{u}\,du.
$$

For the damped Lorentzian oscillator $\chi(\omega) = (\omega_0^2 - \omega^2 - i\gamma\omega)^{-1}$ ($\omega_0 = 2, \gamma = 0.8$), singularity-subtracted quadrature verifies $\chi_1(\omega)$ across 6 frequencies to `max_kk_err = 1.665e-15` and the DC static sum rule $\chi_1(0) = 1/4$ to `5.829e-16`.

## Failure-Wall Control (Acausal Zero-Phase Filter Pre-Ringing)

A purely real zero-phase response $H(\omega) = (1 + \omega^2)^{-1}$ ($\operatorname{Im} H \equiv 0$) has symmetric impulse response $h(t) = \frac{1}{2} e^{-\lvert t \rvert}$, leaking exactly **$50\%$ of its energy into negative time $t < 0$** (acausal pre-ringing) and violating Kramers–Kronig by $1.0000$ at DC (`H(0) = 1` vs `KK[0] = 0`).

## Verification Summary

- **Pure-Rust Oracle (`kramers_kronig_hilbert_oracle.rs`):** `max_kk_err = 1.665e-15`, `dc_exact = 0.250000`, `dc_sum_rule_err = 5.829e-16`; acausal wall `neg_energy_frac = 0.5000`, `acausal_kk_viol = 1.0000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
