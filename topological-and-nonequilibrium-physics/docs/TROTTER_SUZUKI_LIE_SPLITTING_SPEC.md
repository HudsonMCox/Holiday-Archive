# Lie–Trotter vs. Strang–Suzuki Product-Formula Splitting & Non-Commutativity Wall

## 1. Domain & Frontier Problem
Simulating quantum Hamiltonian dynamics $U(t) = \exp(-i t (A + B))$ for non-commuting generators $[A, B] \ne 0$ relies on operator splitting product formulas. First-order Lie–Trotter $(e^{-i\Delta t A} e^{-i\Delta t B})^N$ incurs $O(\Delta t)$ global error, whereas symmetric second-order Strang–Suzuki $(e^{-i\frac{\Delta t}{2} A} e^{-i\Delta t B} e^{-i\frac{\Delta t}{2} A})^N$ cancels all even Baker–Campbell–Hausdorff error terms to achieve $O(\Delta t^2)$ accuracy while preserving exact $SU(2)$ unitarity.

## 2. Exact Pure-Rust Numerical Oracle (`trotter_suzuki_splitting_oracle.rs`)
On $H = X + Z$ ($[X, Z] = -2iY \ne 0$) at $t = 1.0$:
- **Order-of-Accuracy Slopes:** Halving $\Delta t$ ($N = 8 \to 16$) shrinks Lie–Trotter error by `2.0035x` ($O(\Delta t)$) and Strang–Suzuki error by `4.0075x` ($O(\Delta t^2)$). At $N = 64$, Strang–Suzuki (`9.448e-5`) beats Lie–Trotter (`1.543e-2`) by `163.37x`.
- **Exact $SU(2)$ Unitarity & Commuting Control:** Unitarity error $\lVert U^\dagger U - I \rVert_F = 3.548 \times 10^{-14}$; commuting control $[Z, Z] = 0$ achieves `split_err = 2.220e-16`.
- **Honest Failure Wall (Naive $N = 1$ Non-Commutativity Wall):** Single-step splitting at $t = 1.0$ suffers massive commutator error `1.130260` ($> 1.13$, vs. `0.000` when commuting).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayTrotterSuzukiLieSplittingMaster.lean`):** 16 machine-checked theorems covering order-1 vs. order-2 error scaling, $SU(2)$ determinant preservation, time-reversibility, and the $N=1$ non-commutativity wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayTrotterSuzukiLieSplittingVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
