# Holevo Accessible Information Bound, Helstrom Gap & Super-Holevo Compression Wall

## 1. Domain & Frontier Problem
Holevo's theorem limits the classical mutual information extractable from any quantum ensemble $\mathcal{E} = \lbrace (p_i, \rho_i) \rbrace$ in a $d$-dimensional Hilbert space:

$$
I_{\mathrm{acc}}(\mathcal{E}) \le \chi(\mathcal{E}) = S(\bar{\rho}) - \sum_i p_i S(\rho_i) \le \ln d.
$$

Orthogonal states saturate $\chi = \ln d$, non-orthogonal pure states exhibit a strict gap $I_{\mathrm{Helstrom}} < \chi < \ln d$, and encoding $4$ classical symbols ($2$ bits) into $1$ qubit hits an irreversible $50\%$ Holevo capacity wall.

## 2. Exact Pure-Rust Numerical Oracle (`holevo_quantum_bound_oracle.rs`)
- **Orthogonal Qubit Saturation:** $\chi = \ln 2 = 0.693147180560$ (`err = 0.000e0`).
- **Non-Orthogonal Symmetric Ensemble ($\langle \psi_+ \vert \psi_- \rangle = 1/2$):** $I_{\mathrm{Helstrom}} = 0.447372 < \chi = H_2(3/4) = 0.562335 < \ln 2 = 0.693147$ (`gap = 0.114963`).
- **Honest Failure Wall (Super-Holevo Packing of 4 States into 1 Qubit):** Source entropy $\ln 4 = 1.386294$ vs. hard ceiling $\ln 2 = 0.693147$ — exact `50.0%` irreversible loss.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayHolevoQuantumCapacityMaster.lean`):** 16 machine-checked theorems covering Helstrom bounds, exact hierarchy, and the $50\%$ Holevo loss identity (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayHolevoQuantumCapacityVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
