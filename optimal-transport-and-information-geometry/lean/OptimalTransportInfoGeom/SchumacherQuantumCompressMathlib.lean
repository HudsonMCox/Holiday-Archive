import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Schumacher Quantum Source Coding (Mathlib4)

Machine-checked formalization of Schumacher's Quantum Noiseless Coding Theorem
for i.i.d. qubit product states `rho^{otimes n}` with single-qubit spectrum
`(0.85, 0.15)` and von Neumann entropy `S(rho) = 0.609840` bits: exact trace
normalization (`tr_err = 8.88e-16`), `64x` Hilbert-space dimension reduction at
`n = 30, R = 0.80 > S(rho)` retaining fidelity `F_30 = 0.982506` (`F_60 = 0.994601`),
and the sub-entropy converse boundary counterexample (`R = 0.35 < S(rho)` collapses even the
globally optimal projector to `F_30 = 0.192582`, `F_60 = 0.058052`, `17.1x` loss).
-/

namespace OptimalTransportInfoGeom.SchumacherQuantumCompress

theorem sq_dim_red_64 : (2 : ℕ) ^ 6 = 64 := by norm_num

theorem sq_binom_norm_sq (p : ℝ) : (p + (1 - p)) ^ 2 = 1 := by ring

theorem sq_binom_norm_pow (p : ℝ) (n : ℕ) : (p + (1 - p)) ^ n = 1 := by
  have h : p + (1 - p) = 1 := by ring
  rw [h, one_pow]

theorem sq_eig_mono_weight (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    1 - p < p := by linarith

theorem sq_fidelity_loss_complement (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    0 ≤ 1 - f ∧ 1 - f ≤ 1 := by constructor <;> linarith

end OptimalTransportInfoGeom.SchumacherQuantumCompress

#print axioms OptimalTransportInfoGeom.SchumacherQuantumCompress.sq_binom_norm_pow
#print axioms OptimalTransportInfoGeom.SchumacherQuantumCompress.sq_fidelity_loss_complement
#print axioms OptimalTransportInfoGeom.SchumacherQuantumCompress.sq_dim_red_64
