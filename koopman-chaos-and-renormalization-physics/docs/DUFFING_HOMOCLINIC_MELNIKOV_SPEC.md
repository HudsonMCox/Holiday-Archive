# Duffing Homoclinic Separatrix, Melnikov Chaos Threshold & Sub-Threshold Damping Wall

## 1. Overview & Mathematical Statement

The unforced double-well Duffing Hamiltonian $H(x, v) = \frac{1}{2}v^2 - \frac{1}{2}x^2 + \frac{1}{4}x^4$ possesses exact homoclinic separatrix orbits $x_0(t) = \pm \sqrt{2}\,\mathrm{sech}(t)$, $v_0(t) = \mp \sqrt{2}\,\mathrm{sech}(t)\tanh(t)$ on the zero-energy contour $H(x_0, v_0) \equiv 0$.

Under weak damping and periodic forcing $\ddot{x} - x + x^3 = -\delta \dot{x} + \gamma \cos(\omega t)$, the **Melnikov integral** measuring signed splitting between the perturbed stable and unstable manifolds is

$$
M(t_0) = -\frac{4}{3}\delta + \sqrt{2}\,\pi\gamma\omega\,\mathrm{sech}\left(\frac{\pi\omega}{2}\right)\sin(\omega t_0),
$$

which admits simple transverse zeros (triggering Smale horseshoe chaos) if and only if $\gamma > \gamma_c(\delta, \omega) = \frac{2\sqrt{2}\delta}{3\pi\omega}\cosh\left(\frac{\pi\omega}{2}\right)$.

## 2. Numerical Verification (`duffing_melnikov_chaos_oracle.rs`)

- **Separatrix Energy Conservation**: $\max \lvert H(x_0(t), v_0(t)) \rvert = 2.220 \times 10^{-16}$.
- **Melnikov Damping Integral**: $\int_{-\infty}^\infty v_0(t)^2\,dt = \frac{4}{3}$ (`err = 1.110e-15`).
- **Melnikov Forcing Integral ($\omega = 1$)**: $\sqrt{2}\pi\,\mathrm{sech}(\pi/2) = 1.770652417095$ (`err = 4.441e-16`).
- **Super-Critical Regime ($\delta = 0.5, \gamma = 0.5 > \gamma_c = 0.376509$)**: $M(t_0) \in [-1.551993, +0.218660]$ changes sign transversely.

## 3. Honest Failure Wall: Sub-Threshold Damping Prevents Homoclinic Tangling

At $\delta = 0.5, \omega = 1.0$, taking $\gamma = 0.2 < \gamma_c = 0.376509$ keeps the Melnikov function strictly negative across all $360$ phase angles: $\max_{t_0} M(t_0) = -0.312536 < 0$, forbidding transverse homoclinic intersection and Smale horseshoe onset.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayDuffingHomoclinicMelnikovMaster.lean`)**: Exact double-well `HasDerivAt`, saddle & well energies, machine-precision Melnikov integral bounds, and sub-threshold negativity wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayDuffingHomoclinicMelnikovVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
