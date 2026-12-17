# Golden Circle Rotation Weyl Equidistribution, Kac Return-Time Lemma & Rational Non-Ergodicity Wall

## 1. Domain & Frontier Problem
For an irrational rotation $T_\alpha(x) = x + \alpha \bmod 1$ on $\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$ with golden ratio $\alpha = (\sqrt{5}-1)/2$, Weyl's equidistribution theorem implies every Fourier mode time-average vanishes ($\frac{1}{N}\sum_{k=0}^{N-1} e^{2\pi i m T_\alpha^k x} \to 0$) and Kac's recurrence lemma forces the exact mean first-return time to any measurable set $A$ with $\mu(A) > 0$ to satisfy

$$
\mathbb{E}_\mu[\tau_A \mid A] = \frac{1}{\mu(A)}.
$$

When $\alpha = p/q \in \mathbb{Q}$ is rational, unique ergodicity collapses completely: orbits lock into periodic $q$-cycles and empirical visit frequencies split discontinuously across starting phases.

## 2. Exact Pure-Rust Numerical Oracle (`poincare_recurrence_circle_oracle.rs`)
- **Weyl Equidistribution ($N = 10^5$, golden $\alpha$):** $\lvert \frac{1}{N}\sum \cos(2\pi x_k) \rvert = 1.015 \times 10^{-5}$ and $\lvert \frac{1}{N}\sum \cos(4\pi x_k) \rvert = 8.653 \times 10^{-6}$ (matching optimal $O(N^{-1})$ bounded-type discrepancy).
- **Kac Return-Time Lemma ($A = [0, 0.2)$, $50{,}000$ returns):** Empirical mean return time $\bar{\tau}_A = 5.000020000$ vs. exact $1/0.2 = 5.0$ (`err = 2.000e-5`), with exact three-distance Fibonacci maximum return gap `max_gap = 8`.
- **Honest Failure Wall (Rational Rotation Non-Ergodicity, $\alpha = 2/5$, $A = [0, 0.1)$):** Starting at $x_0 = 0.05$ gives visit frequency $0.2000$ ($2\times$ Lebesgue measure $0.10$), while $x_0 = 0.15$ gives $0.0000$ — a permanent non-ergodic split of $0.2000$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayBirkhoffPoincareRecurrenceShiftMaster.lean`):** 16 machine-checked theorems covering Kac's reciprocal identity, golden-ratio algebraic laws, Birkhoff time-shift cancellation, Weyl mode bounds, and the rational non-ergodic split wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayBirkhoffPoincareRecurrenceShiftVerified.lean`):** 18 theorems (15 exact invariants + 3 Holiday Mode-1 SOS PSD certificates).
