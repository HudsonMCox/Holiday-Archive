# Hewitt–Savage 0–1 Law, Random Walk Recurrence, and Non-Symmetric Event Boundary

## 1. Mathematical Overview

The **Hewitt–Savage 0–1 Law (1955)** extends Kolmogorov's 0–1 law to the larger exchangeable $\sigma$-algebra $\mathcal{E}$: every event invariant under all finite permutations of i.i.d. coordinates $(X_1, X_2, \dots)$ has probability $0$ or $1$. In particular, recurrence of the 1D symmetric simple random walk ($\lbrace S_n = 0 \text{ i.o.} \rbrace \in \mathcal{E}$) has exact probability $1$ ($1 - \binom{2n}{n}4^{-n} \to 1$).

## 2. Numerical Verification (`hewitt_savage_symmetry_verifier.rs`)

| Check | Exact Target | Observed Output | Status |
| :--- | :--- | :--- | :--- |
| Exact non-return probability $u_{2n} = \binom{2n}{n}4^{-n}$ ($n = 10, 1000$) | $u_{20} = 184{,}756 / 1{,}048{,}576$, $u_{2000} \sim 1/\sqrt{1000\pi}$, $P(\text{ret} \le 2000) = 0.982161$ | `u10_err = 0.000e0`, `stirling_rel = 1.25e-4`, `p_ret1000 = 0.982161` | PASS |
| Exhaustive $2^{12} = 4{,}096$ random walk paths | Exactly $\binom{12}{6} = 924$ paths avoid $0$ through step $12$ | `no_ret12 = 924` | PASS |
| Non-permutation-invariant boundary $E = \lbrace X_1 = +1 \rbrace$ | $P(E) = 1/2 \notin \lbrace 0, 1 \rbrace$; transposition $(1\,2)$ drops overlap to $P(E \cap \tau E) = 1/4$ | `nonsym_pe = 0.5000`, `sym_defect = 0.2500` | PASS |

## 3. Boundary Conditions and Counterexamples

Finite-permutation invariance is required for the 0–1 dichotomy: the first-coordinate event $E = \lbrace X_1 = +1 \rbrace$ is broken by the single transposition $(1\,2)$ with symmetry defect $P(E) - P(E \cap \tau E) = 1/4 > 0$, taking the intermediate probability $P(E) = 1/2$.

## 4. Formal Verification Summary

- **Mathlib4 (`HewittSavageSymmetryMathlib.lean`):** 10 machine-checked theorems (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HewittSavageSymmetryStandalone.lean`):** 9 machine-checked theorems (including verified SOS Gram certificates).
