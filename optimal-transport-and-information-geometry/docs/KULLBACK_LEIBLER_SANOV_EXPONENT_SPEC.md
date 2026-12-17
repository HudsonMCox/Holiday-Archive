# Sanov Large Deviations, Csiszár I-Projection Pythagorean Law & Reverse-KL / CLT Tail Wall

## 1. Overview & Mathematical Statement

Given a reference discrete distribution $q = (0.5, 0.3, 0.2)$ on $X \in \lbrace 0, 1, 2 \rbrace$ ($\mathbb{E}_q[X] = 0.7$, $\mathrm{Var}_q(X) = 0.61$) and the rare-event convex set $E = \lbrace p \in \Delta_3 : \mathbb{E}_p[X] \ge 1.4 \rbrace$, **Sanov's theorem** states that the empirical distribution $\hat{P}_n$ satisfies

$$
-\frac{1}{n} \ln \mathbb{P}_q(\hat{P}_n \in E) \longrightarrow I^{\ast} = \inf_{p \in E} D_{\mathrm{KL}}(p \Vert q) = D_{\mathrm{KL}}(p^{\ast} \Vert q),
$$

where the unique I-projection $p^{\ast}$ is the exponential tilt $p_i^{\ast} = q_i e^{\lambda^{\ast} x_i} / Z(\lambda^{\ast})$ ($\lambda^{\ast} = 1.087363063106$, $I^{\ast} = 0.374941587818$). Furthermore, every $p \in E$ obeys **Csiszár's Pythagorean inequality**

$$
D_{\mathrm{KL}}(p \Vert q) \ge D_{\mathrm{KL}}(p \Vert p^{\ast}) + D_{\mathrm{KL}}(p^{\ast} \Vert q),
$$

with exact equality on the boundary hyperplane $\mathbb{E}_p[X] = 1.4$.

## 2. Numerical Verification (`kl_sanov_exponent_oracle.rs`)

- **Exponential Tilt Precision**: $\lvert \mathbb{E}_{p^{\ast}}[X] - 1.4 \rvert = 0.000\text{e}0$.
- **Boundary Pythagorean Equality**: Across 99 boundary points, `boundary_pyth_max_err = 3.331e-16`.
- **Interior Pythagorean Inequality**: `0` violations across the dense 5,151-point simplex grid.
- **Exact Multinomial Convergence ($n = 80$)**: $-\frac{1}{80}\ln \mathbb{P}_q(\bar{X}_{80} \ge 1.4) = 0.405157084$ (`gap_to_I* = 0.030215`).

## 3. Honest Failure Walls

1. **KL Asymmetry / Reverse-KL Failure**: $D_{\mathrm{KL}}(p^{\ast} \Vert q) = 0.374941588 \neq 0.386212556 = D_{\mathrm{KL}}(q \Vert p^{\ast})$ (`gap = 0.011271`), showing that reverse KL is not the Sanov rate function.
2. **Naive Gaussian CLT Far-Tail Breakdown**: At the extreme boundary $\mu = 2.0$, the exact Sanov exponent is $-\ln(0.2) = \ln 5 = 1.609437912$, whereas the quadratic Gaussian CLT approximation predicts $(2.0 - 0.7)^2 / (2 \cdot 0.61) = \frac{169}{122} = 1.385245902$ — an exponential rate underestimation of **13.93%**.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayKullbackLeiblerSanovExponentMaster.lean`)**: Exact simplex/moment/variance identities, boundary affine parametrization, `HasDerivAt`, and both KL asymmetry and CLT tail underestimation walls (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayKullbackLeiblerSanovExponentVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
