# Kesten 2D Bond Percolation Self-Duality, Wheatstone RG Slope & 1D Chain Wall

## 1. Domain & Frontier Problem
Planar self-duality fixes the exact 2D square-lattice bond percolation threshold at $p_c = 1/2$ (Kesten's theorem). On the finite self-dual 5-bond Wheatstone bridge, the exact spanning polynomial $R_5(p) = 2p^2 + 2p^3 - 5p^4 + 2p^5$ satisfies exact duality $R_5(p) + R_5(1 - p) \equiv 1$, fixes $p_c = 1/2$, and exhibits an unstable RG fixed point with slope $R_5'(1/2) = 13/8 = 1.625 > 1$ amplifying probabilities away from $1/2$. In $1$D, no sub-unit percolation threshold exists ($p_c(1\mathrm{D}) = 1$).

## 2. Exact Pure-Rust Combinatorial Oracle (`kesten_percolation_2d_oracle.rs`)
- **Self-Dual Wheatstone Bridge (32 configs):** Exactly `16/32` spanning states give $R_5(1/2) = 0.5$ (`err = 0.000e0`), duality residual `2.220e-16`, RG amplification $R_5(0.8) = 0.911360$, $R_5(0.2) = 0.088640$, $R_5'(0.5) = 13/8 = 1.625$ (`err = 5.095e-12`).
- **Honest Failure Wall (1D Chain at $L = 20, p = 0.8$):** Spanning probability collapses to $0.8^{20} = 0.011529$ — `79.05x` below 2D $R_5(0.8)$.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayKestenPercolationBond2dMaster.lean`):** 16 machine-checked theorems including exact universal polynomial self-duality `kp_wheatstone_self_duality`, exact RG factorization `R_5(p) - p = p(p-1)(2p-1)(p^2-p-1)`, and the 1D decay wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayKestenPercolationBond2dVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
