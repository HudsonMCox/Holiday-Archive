# Green–Kubo Linear Response, Einstein–Smoluchowski FDT & Ballistic Divergence Wall

## 1. Domain & Frontier Problem
The Green–Kubo formula links macroscopic transport coefficients directly to time-integrated equilibrium microscopic fluctuations. For a damped Brownian particle with velocity autocorrelation $C_v(t) = (k_B T / m) e^{-\gamma t}$, the diffusion coefficient obeys the exact Einstein–Smoluchowski fluctuation–dissipation relation, and its Fourier transform yields the Lorentzian Wiener–Khinchin power spectral density:

$$
D = \int_0^\infty C_v(t)\,dt = \frac{k_B T}{m \gamma}, \qquad S_v(\omega) = \frac{2 D \gamma^2}{\omega^2 + \gamma^2}, \qquad \frac{1}{2\pi}\int_{-\infty}^\infty S_v(\omega)\,d\omega = C_v(0).
$$

Removing friction ($\gamma \to 0$) destroys autocorrelation decay, causing the running Kubo integral $D(T) = \int_0^T C_v(t)\,dt = (k_B T / m) T$ to diverge linearly in time (ballistic super-diffusion wall).

## 2. Exact Pure-Rust Numerical Oracle (`kubo_green_linear_response_oracle.rs`)
At $k_B T = 3.0, m = 1.5, \gamma = 4.0$ ($v_{\mathrm{th}}^2 = 2.0$, exact $D = 0.5$):
- **Green–Kubo Integral:** 16,000-panel Simpson quadrature matches exact $D = 0.5$ to `err = 2.153e-13`.
- **Wiener–Khinchin Sum Rule:** $S_v(0) = 2D = 1.0$, half-power $S_v(\gamma) = D = 0.5$, and trigonometric Parseval variance matches $C_v(0) = 2.0$ to `err = 7.994e-14`.
- **Honest Failure Wall (Undamped Ballistic $\gamma = 0$):** Running integral explodes linearly from $D(10) = 20.0$ to $D(100) = 200.0$ (`400.0x` damped $D$).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayKuboGreenLinearResponseMaster.lean`):** 16 machine-checked theorems including Lorentzian zero-frequency peak optimality, half-power bandwidth exactness, Einstein FDT identity, and ballistic linear divergence (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayKuboGreenLinearResponseVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
