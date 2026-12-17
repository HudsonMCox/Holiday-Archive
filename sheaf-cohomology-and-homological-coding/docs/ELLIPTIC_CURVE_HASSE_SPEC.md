# Elliptic Curves over Finite Fields E(F_p), Group Law & Hasse–Weil Bound

- **Mathlib4 Suite:** `HolidayEllipticCurveHasseMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayEllipticCurveHasseVerified.lean`
- **Pure-Rust Numerical Oracle:** `birch_bsd_elliptic_ecdh_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

A smooth short Weierstrass elliptic curve $E: y^2 = x^3 + a x + b$ over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \not\equiv 0 \pmod p$) forms a finite Abelian group under chord-and-tangent addition, whose cardinality satisfies the **Hasse–Weil Theorem**:

$$
\lvert \# E(\mathbb{F}_p) - (p + 1) \rvert \le 2 \sqrt{p}, \qquad a_p^2 - 4p \le 0.
$$

## 2. Verified Formal & Numerical Results

- **Exhaustive $E(\mathbb{F}_{29})$ Group-Law Audit (`y^2 = x^3 + 2x + 3`, `#E = 36`):** Checked all `46,656` triples with `0` associativity violations and `0` commutativity violations; $\lvert a_{29} \rvert = 6 \le 2\sqrt{29} = 10.770$.
- **`secp256k1` Family (`y^2 = x^3 + 7`, $p = 31..509$):** `0` Hasse–Weil violations (`max |a_p|/(2 sqrt(p)) = 0.9878 <= 1.0`).
- **Honest Singular Curve Wall ($y^2 = x^3$):** $\Delta = 0$ breaks the tangent law at $(0, 0)$.
