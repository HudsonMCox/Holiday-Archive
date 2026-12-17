# Galois Finite Fields F_{2^m}, Primitive LFSR m-Sequences & AES Frobenius Endomorphism

- **Mathlib4 Suite:** `HolidayGaloisLfsrFrobeniusMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayGaloisLfsrFrobeniusVerified.lean`
- **Pure-Rust Numerical Oracle:** `galois_polynomial_factor_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

Over finite fields $\mathbb{F}_{2^m} = \mathbb{F}_2[x] / (p(x))$, the **Frobenius endomorphism** $\Phi(a) = a^2$ is a field automorphism satisfying $(a + b)^2 = a^2 + b^2$ identically. When the feedback polynomial $p(x)$ is **primitive** of degree $m$, the Linear Feedback Shift Register (LFSR) visits every non-zero state in a single maximal-length cycle of period $L = 2^m - 1$ with optimal Golomb two-level periodic autocorrelation:

$$
R(0) = 2^m - 1, \qquad R(\tau) = -1 \quad (1 \le \tau \le 2^m - 2).
$$

## 2. Verified Formal & Numerical Results

- **Primitive LFSR Maximal Periods:** Verified exact $2^m - 1$ periods across degrees 5 (`31`), 7 (`127`), 10 (`1,023`), and 12 (`4,095`).
- **Ideal Golomb Two-Level Autocorrelation ($L = 127$):** $R(0) = +127$ and $R(\tau) = -1$ across all `126` non-zero shifts with `0` deviation.
- **AES $\mathbb{F}_{256}$ Frobenius Endomorphism (`65,536` pairs):** `0` violations across all $(a, b) \in \mathbb{F}_{256}^2$.
- **Honest Reducible LFSR Collapse Wall:** Reducible deg-7 feedback collapses to period `8 << 127` (`15.9x` shorter).
