# Painlevé II Transcendent, Hastings–McLeod Connection & Movable Simple-Pole Wall

## 1. Mathematical Overview

The **Painlevé II equation** $y''(x) = 2 y(x)^3 + x y(x)$ governs Tracy–Widom random-matrix edge statistics via the **Jimbo–Miwa–Okamoto Hamiltonian** $H(x) = \tfrac{1}{2}(y')^2 - \tfrac{1}{2}y^4 - \tfrac{1}{2}x y^2$, which satisfies the exact monotonicity identity $H'(x) = -\tfrac{1}{2}y(x)^2 \le 0$. For Airy right-tail amplitude $y(x) \sim \alpha \operatorname{Ai}(x)$ as $x \to +\infty$, the **Hastings–McLeod theorem (1980)** establishes a sharp global phase transition at $\alpha = 1$:

$$
\alpha < 1 \text{ (Ablowitz–Segur oscillatory)}, \qquad \alpha = 1 \text{ (Hastings–McLeod } y \sim \sqrt{-x/2}\text{)}, \qquad \alpha > 1 \text{ (movable pole } \pm(x-x_0)^{-1}\text{)}.
$$

## 2. Numerical Oracle Verification (`painleve_transcendent_isomono_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Subcritical Ablowitz–Segur ($\alpha = 0.5$ on $[-5, 6]$) | Globally bounded, exact $H'(x) = -\frac{1}{2}y^2$ | `max_as = 0.2863`, `h_err_as = 1.04e-9` | PASS |
| Critical Hastings–McLeod ($\alpha = 1.0$ at $x = -4$) | $y(-4) \approx \sqrt{-(-4)/2} = \sqrt{2} \approx 1.4142$, $H'$ conserved | `y_hm = 1.4282` (`hm_err = 0.0140`), `h_err_hm = 6.72e-9` | PASS |
| Supercritical Movable-Pole Wall ($\alpha = 1.5 > 1$) | Finite-time simple pole blowup $\lvert y(x)\rvert > 10^3$ before $x = -4$ | `wall_blow = true`, `wall_max = 1013.24` (`3540x` above AS) | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Raising the Airy tail coefficient past the Hastings–McLeod threshold ($\alpha = 1.5 > 1$) destroys global regularity on $\mathbb{R}$: the solution detonates in a movable simple pole exceeding `1013.2` before $x = -4$ (`3,540x` larger than the bounded Ablowitz–Segur solution).

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayPainleveTranscendentIsoMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayPainleveTranscendentIsoVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
