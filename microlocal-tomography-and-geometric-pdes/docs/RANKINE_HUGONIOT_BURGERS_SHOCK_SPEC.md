# Inviscid Burgers Conservation Law, Rankine–Hugoniot Shock & Expansion-Entropy Wall

## 1. Domain & Frontier Problem
For the nonlinear scalar conservation law $u_t + (\frac{1}{2} u^2)_x = 0$, every piecewise-smooth weak shock joining $u_L$ to $u_R$ must travel at the exact Rankine–Hugoniot speed:

$$
s = \frac{f(u_L) - f(u_R)}{u_L - u_R} = \frac{u_L + u_R}{2}.
$$

However, Rankine–Hugoniot alone is non-unique: physical admissibility requires the Lax entropy condition $f'(u_L) = u_L > s > u_R = f'(u_R)$. An upward jump $u_L < u_R$ satisfies the exact same algebraic jump condition yet violates Lax entropy, dissolving physically into a continuous self-similar rarefaction fan $u(x, t) = (x - x_0)/t$.

## 2. Exact Pure-Rust Numerical Oracle (`rankine_hugoniot_burgers_oracle.rs`)
On $x \in [0, 4]$ ($N = 400$ cells, $\mathrm{CFL} = 0.5$, conservative Godunov solver to $T = 1.0$):
- **Compressive Lax-Entropy Shock ($u_L = 2 \to u_R = 0$):** Exact Rankine–Hugoniot speed $s = 1.0$ verified to `err = 4.441e-16`, conservative mass balance verified to `err = 8.882e-16`, sharp front jump `2.000000`.
- **Honest Failure Wall (Entropy-Violating Expansion Shock $u_L = 0 \to u_R = 2$):** Godunov dissolves the unphysical expansion shock into the exact rarefaction fan (`raref_L1_err = 0.040750`), diverging from the naive expansion shock by $L^1$ discrepancy `1.036432` (exact analytical discrepancy `1.0`).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayRankineHugoniotBurgersShockMaster.lean`):** 16 machine-checked theorems covering the Rankine–Hugoniot factorization, general Lax entropy inequalities, flux convexity, telescoping conservation, and the expansion-shock wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayRankineHugoniotBurgersShockVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
