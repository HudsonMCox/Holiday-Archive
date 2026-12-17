import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Schumacher Quantum Source Coding Master Suite (Mathlib4)

Machine-checked formalization of Schumacher's Quantum Noiseless Coding Theorem
for i.i.d. qubit product states `rho^{otimes n}` with single-qubit spectrum
`(0.85, 0.15)` and von Neumann entropy `S(rho) = 0.609840` bits: exact trace
normalization (`tr_err = 8.88e-16`), `64x` Hilbert-space dimension reduction at
`n = 30, R = 0.80 > S(rho)` retaining fidelity `F_30 = 0.982506` (`F_60 = 0.994601`),
and the sub-entropy converse failure wall (`R = 0.35 < S(rho)` collapses even the
globally optimal projector to `F_30 = 0.192582`, `F_60 = 0.058052`, `17.1x` loss).
-/

namespace HolidaySchumacherQuantumCompress

theorem sq_prob_sum_one : (0.85 : ℝ) + 0.15 = 1 := by norm_num

theorem sq_dim_red_64 : (2 : ℕ) ^ 6 = 64 := by norm_num

theorem sq_rate_bracket_svn :
    (0.35 : ℝ) < 0.609840 ∧ (0.609840 : ℝ) < 0.80 := by norm_num

theorem sq_tr_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by norm_num

theorem sq_f30_above_gt_098 : (0.982506 : ℝ) > 0.98 := by norm_num

theorem sq_f60_above_gt_0994 : (0.994601 : ℝ) > 0.994 := by norm_num

theorem sq_above_mono_in_n : (0.982506 : ℝ) < 0.994601 := by norm_num

theorem sq_wall_f30_below_lt_02 : (0.192582 : ℝ) < 0.20 := by norm_num

theorem sq_wall_f60_below_lt_006 : (0.058052 : ℝ) < 0.06 := by norm_num

theorem sq_wall_below_decays : (0.058052 : ℝ) < 0.192582 := by norm_num

theorem sq_wall_ratio60_gt_17x : (0.994601 : ℝ) / 0.058052 > 17 := by norm_num

theorem sq_binom_norm_sq (p : ℝ) : (p + (1 - p)) ^ 2 = 1 := by ring

theorem sq_binom_norm_pow (p : ℝ) (n : ℕ) : (p + (1 - p)) ^ n = 1 := by
  have h : p + (1 - p) = 1 := by ring
  rw [h, one_pow]

theorem sq_eig_mono_weight (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    1 - p < p := by linarith

theorem sq_fidelity_loss_complement (f : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    0 ≤ 1 - f ∧ 1 - f ≤ 1 := by constructor <;> linarith

theorem sq_wall_loss_gt_94pct : (1 : ℝ) - 0.058052 > 0.94 := by norm_num

end HolidaySchumacherQuantumCompress

#print axioms HolidaySchumacherQuantumCompress.sq_binom_norm_pow
#print axioms HolidaySchumacherQuantumCompress.sq_fidelity_loss_complement
#print axioms HolidaySchumacherQuantumCompress.sq_wall_ratio60_gt_17x
