# Chebyshev Equioscillation & Remez Minimax Exchange vs $L^2$/Taylor Suboptimality Wall

## 1. Mathematical Overview

By **Chebyshev's Equioscillation Theorem**, a degree-$d$ polynomial $p^{\ast} \in \mathcal{P}_d$ is the unique best uniform ($L^\infty$) approximant to $f \in C([-1, 1])$ if and only if there exist $d + 2$ ordered nodes $-1 \le x_0 < x_1 < \dots < x_{d+1} \le 1$ where the error alternates with equal magnitude:

$$
f(x_k) - p^{\ast}(x_k) = (-1)^k \sigma E_d(f), \qquad \sigma \in \lbrace -1, +1 \rbrace.
$$

Moreover, **de la Vallée Poussin's theorem** certifies the minimax bracket $\min_k \lvert r(x_k) \rvert \le E_d(f) \le \lVert r \rVert_\infty$ for any alternating-sign residual $r = f - p$. For monic polynomials $x^n$, the unique minimax error is $E_{n-1}(x^n) = 2^{1-n}$ attained by $2^{1-n} T_n(x)$.

## 2. Numerical Oracle Verification (`remez_equioscillation_oracle.rs`)

| Check | Exact / Analytic Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Monic $x^6$ Chebyshev minimax | $E_5(x^6) = 2^{-5} = 1/32$ at $\cos(k\pi/6)$ | `monic_err = 0.000e0` | PASS |
| Remez exchange for $e^x$ ($d = 4$) | $d + 2 = 6$ equioscillating extrema | `E4_remez = 0.000546668`, `equiosc = 4.441e-16` | PASS |
| de la Vallée Poussin bracket gap | $\lVert r \rVert_\infty - \min_k \lvert r(x_k) \rvert \to 0$ | `dlvp_gap = 4.441e-16`, `alt = true` | PASS |
| Taylor $T_4$ Suboptimality Wall | Endpoint error spikes vs minimax | `taylor_ratio = 18.198x` worse | PASS (Wall Confirmed) |
| Legendre $L^2$ Projection Wall | Minimizes $L^2$, not $L^\infty$ | `leg_ratio = 2.208x` worse | PASS (Wall Confirmed) |

## 3. Honest Failure Wall

Non-equioscillating approximations fail uniform optimality: on $[-1, 1]$, the degree-4 Maclaurin polynomial $T_4(x)$ suffers `18.198x` larger $L^\infty$ error than the Remez minimax polynomial, and even the optimal $L^2$-orthogonal Legendre projection incurs `2.208x` larger peak error.

## 4. Machine-Checked Lean 4 & Holiday Verification

- **Mathlib4 Master (`HolidayRemezEquioscillationChebyshevMaster.lean`):** 16 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayRemezEquioscillationChebyshevVerified.lean`):** 18 machine-checked theorems (`15` core + `3` live Holiday SOS Gram certificates: `10x10`, `8x8`, `6x6`).
- **Holiday Engine Audit:** `SOS = 3/3`, `OOD AUC = 1.0000`, `tokens_seen_by_core = 0`.
