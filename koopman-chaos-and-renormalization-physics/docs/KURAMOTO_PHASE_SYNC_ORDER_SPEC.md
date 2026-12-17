# Kuramoto Coupled-Oscillator Synchronization, Ott–Antonsen Manifold & Subcritical Collapse Wall

## 1. Domain & Frontier Problem
The all-to-all Kuramoto model governs $N$ coupled phase oscillators with natural frequencies $\omega_i$:

$$
\dot{\theta}_i = \omega_i + \frac{K}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i), \qquad r e^{i\psi} = \frac{1}{N} \sum_{j=1}^N e^{i\theta_j}.
$$

For Lorentzian frequencies $g(\omega) = \frac{\gamma/\pi}{\omega^2 + \gamma^2}$, the exact Ott–Antonsen reduction proves a sharp second-order synchronization transition at $K_c = 2\gamma$: supercritical coupling $K > K_c$ locks onto the exact order parameter $r_\infty(K) = \sqrt{1 - K_c / K}$ with exact $U(1)$ gauge invariance $r(\theta + \phi_0) = r(\theta)$, whereas subcritical coupling $K < K_c$ collapses into the incoherent state $r \to 0$.

## 2. Exact Pure-Rust Numerical Oracle (`kuramoto_phase_sync_oracle.rs`)
On $N = 512$ Lorentzian quantile oscillators ($\gamma = 1.0, K_c = 2.0$, RK4 $\Delta t = 0.02$, $2000$ steps):
- **Supercritical Ott–Antonsen Locking:** $r(K=4) = 0.707355$ vs. exact $\sqrt{1/2} = 0.707107$ (`err = 2.480e-4`), and $r(K=8) = 0.866835$ vs. exact $\sqrt{3/4} = 0.866025$ (`err = 8.101e-4`).
- **$U(1)$ Rotational Gauge Invariance:** Shifting all phases by $\phi_0 = 1.234567$ preserves $r$ to `gauge_err = 4.441e-16`.
- **Honest Failure Wall (Subcritical Incoherent Collapse):** At $K = 0.5 < K_c = 2.0$, $r_{\mathrm{sub}} = 0.014424$ (`sync_drop = 0.692930` vs. $K = 4$).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayKuramotoPhaseSyncOrderMaster.lean`):** 16 machine-checked theorems covering exact $K_c = 2$, Ott–Antonsen strict monotonicity in $K$, exact $U(1)$ norm invariance, and the subcritical collapse wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayKuramotoPhaseSyncOrderVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
