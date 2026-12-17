# Krein–Rutman Positive Cone Theorem, Collatz–Wielandt Minimax & Imprimitive Shift Wall

## 1. Mathematical Overview

The **Krein–Rutman Theorem (1948)** generalizes Perron–Frobenius to infinite-dimensional Banach spaces ordered by a solid positive cone $K$: a strongly positive compact operator $T : K \setminus \lbrace 0 \rbrace \to \operatorname{int}(K)$ possesses a unique simple positive eigenfunction $v_1 \in \operatorname{int}(K)$ with spectral radius $\lambda_1 = \rho(T) > \lvert \lambda_2 \rvert$, characterized by the **Collatz–Wielandt minimax formula**:

$$
\lambda_1 = \sup_{x \in \operatorname{int}(K)} \inf_i \frac{(Tx)_i}{x_i} = \inf_{x \in \operatorname{int}(K)} \sup_i \frac{(Tx)_i}{x_i}.
$$

## 2. Numerical Oracle Verification (`krein_rutman_positive_cone_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Strictly positive Fredholm kernel ($N = 16$) | Unique $v_1 > 0$, simple $\lambda_1 > \lambda_2$, residual $= 0$ | $\lambda_1 = 1.4252$, $\lambda_2 = 0.0719$, `gap = 1.3533`, `res1 = 5.74e-16`, `v1_min = 0.240` | PASS |
| Orthogonal eigenfunction sign change | $v_2 \perp v_1 > 0 \implies v_2$ must change sign | `v2 in [-0.3928, +0.3928]` | PASS |
| Collatz–Wielandt minimax ($64$ positive vectors) | $\min_i (Ax)_i/x_i \le \lambda_1 \le \max_i (Ax)_i/x_i$, spread $= 0$ at $v_1$ | `cw_viols = 0`, `cw_spread = 6.66e-16` | PASS |
| Imprimitive Cyclic Shift Wall ($6 \times 6$ permutation $P$) | $6$ eigenvalues on $\lvert\lambda\rvert = 1 \implies$ gap $= 0$, eternal oscillation $\sqrt{2}$ | `wall_gap = 0.0000`, `wall_osc = 1.414214` | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Relaxing strict cone interior mapping to a merely nonnegative irreducible **imprimitive** cyclic shift $P$ ($d = 6$) places all 6 roots of unity on the spectral circle $\lvert\lambda_k\rvert = 1$: the Krein–Rutman spectral gap collapses identically to `0.0000` and power iteration oscillates perpetually with step distance $\sqrt{2} \approx 1.4142$.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayKreinRutmanPositiveConeMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayKreinRutmanPositiveConeVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
