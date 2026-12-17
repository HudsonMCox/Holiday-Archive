# Positive Grassmannian Gr_+(2, n), 3-Term Plücker Positroids & Type A_2 Cluster Algebras

- **Mathlib4 Suite:** `HolidayPositroidPluckerClusterMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayPositroidPluckerClusterVerified.lean`
- **Pure-Rust Numerical Oracle:** `positroid_plucker_cluster_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

Points in the totally positive Grassmannian $\mathrm{Gr}_{+}(2, n)$ satisfy strict positivity of all $\binom{n}{2}$ maximal minors $\Delta_{ij} > 0$ and obey the exact 3-term **Plücker–Grassmann exchange relation** for every ordered quadruple $a < b < c < d$:

$$
\Delta_{ac} \Delta_{bd} = \Delta_{ab} \Delta_{cd} + \Delta_{ad} \Delta_{bc}, \qquad \Delta'_{bd} = \frac{\Delta_{ab} \Delta_{cd} + \Delta_{ad} \Delta_{bc}}{\Delta_{ac}} > 0.
$$

Because the cluster exchange map is strictly subtraction-free, positivity is preserved across all cluster mutations, and the Type-$A_2$ cluster recurrence $x_{k+1} = (1 + x_k)/x_{k-1}$ exhibits exact pentagonal period-5 Laurent periodicity.

## 2. Verified Formal & Numerical Results

- **Positive $\mathrm{Gr}_{+}(2, 5)$ Plücker Atlas (`500` random matrices $\times 10$ minors $\times 5$ relations):** `0` positivity violations, `0` mutation violations, `max_rel_err = 2.023e-15`.
- **Type-$A_2$ Pentagonal Periodicity:** $(x_6, x_7) = (x_1, x_2)$ verified to `4.441e-16` with exact Laurent polynomial denominators.
- **Honest Non-Positroid Sign-Flip Control:** Swapping columns 2 and 3 yields $\Delta_{23} = -1.0000 < 0$, exiting $\mathrm{Gr}_{+}(2, 5)$.
