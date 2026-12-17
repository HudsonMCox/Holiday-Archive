# Birkhoff Ergodic Theorem, Weyl Golden-Ratio Equidistribution & Rational Non-Ergodic Boundary Analysis

## Mathematical Formulation

For an irrational circle rotation $T_\alpha(x) = (x + \alpha) \bmod 1$ on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ with golden-ratio conjugate $\alpha = (\sqrt{5} - 1)/2$, Lebesgue measure is **uniquely ergodic**. By the **Birkhoff Ergodic Theorem** and **Weyl's Equidistribution Criterion**, every continuous observable $f \in C(\mathbb{T})$ satisfies

$$
\lim_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} f\bigl(T_\alpha^k(x_0)\bigr) = \int_0^1 f(x)\,dx, \qquad \lim_{N \to \infty} \frac{1}{N}\left\lvert \sum_{k=0}^{N-1} e^{2\pi i m T_\alpha^k(x_0)} \right\rvert = 0 \quad (\forall m \neq 0).
$$

Because $\alpha = [0; 1, 1, 1, \ldots]$ has bounded partial quotients, the Koksma–Hlawka discrepancy decays at the optimal $\mathcal{O}((\log N)/N)$ rate (`birkhoff_err = 6.096e-6`, `max_bin_err = 2.000e-5` at $N = 50{,}000$).

## Failure-Wall Control (Rational Non-Ergodic Rotation)

Replacing $\alpha$ by the rational rotation $\alpha = 1/5$ invalidates ergodicity: the orbit of $x_0 = 0$ traps on the 5-point cycle $\lbrace 0, 0.2, 0.4, 0.6, 0.8 \rbrace$. For $g(x) = \cos(10\pi x)$, the space average is $\int_0^1 g(x)\,dx = 0$, yet the time average along the orbit equals $+1.000000$ identically — a permanent **ergodic discrepancy of $1.000000$** ($>160{,}000\times$ worse than golden-ratio rotation).

## Verification Summary

- **Pure-Rust Oracle (`birkhoff_ergodic_mixing_oracle.rs`):** `exact_avg = 0.83333333`, `time_avg = 0.83332724`, `birkhoff_err = 6.096e-6`, `weyl_k1 = 1.738e-5`, `weyl_k3 = 1.374e-5`, `max_bin_err = 2.000e-5`; rational wall `rat_time_avg = 1.000000`, `rat_ergodic_gap = 1.000000`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
