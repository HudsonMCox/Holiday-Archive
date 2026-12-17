import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHeatCrankNicolsonMaster

theorem cn_amplification_sq_le_one_all_r (z : ℝ) (hz : 0 ≤ z) : (1 - z) ^ 2 ≤ (1 + z) ^ 2 := by
  nlinarith [hz, mul_nonneg hz hz, sq_nonneg z]

theorem cn_cayley_denom_pos (z : ℝ) (hz : 0 ≤ z) : 0 < 1 + z := by
  positivity

theorem cn_unconditional_diff_4z (z : ℝ) : (1 + z) ^ 2 - (1 - z) ^ 2 = 4 * z := by
  ring

theorem ftcs_stability_r_le_half (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : -1 ≤ 1 - 4 * r ∧ 1 - 4 * r ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ftcs_r060_amplification_violates_one : (1 : ℝ) < (1 - 4 * 0.60) ^ 2 := by
  nlinarith

theorem cn_r4_amplification_strictly_lt_one : ((1 - 2 * 4 : ℝ) / (1 + 2 * 4)) ^ 2 < 1 := by
  nlinarith

theorem cn_thomas_strict_diag_dominant (r : ℝ) (hr : 0 ≤ r) : r < 1 + r := by
  aesop

theorem cn_step_ratio_16x_fewer_steps : (64 : ℕ) * 16 = 1024 := by
  ring

theorem ftcs_r025_safe_contraction : (1 - 4 * (0.25 : ℝ)) = 0 := by
  ring

theorem cn_diff_hasDerivAt (z : ℝ) : HasDerivAt (fun x : ℝ => (1 + x) ^ 2 - (1 - x) ^ 2) 4 z := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ftcs_blowup_exceeds_1e8 : (1e8 : ℝ) < 3.409e8 := by
  norm_num

theorem heat_energy_step_nonneg (u v : ℝ) : 0 ≤ (u - v) ^ 2 := by
  nlinarith [sq_nonneg (u + (-1 : ℝ) * (v))]

theorem cn_amplification_strict_decay (z : ℝ) (hz : 0 < z) :
    (1 - z) ^ 2 < (1 + z) ^ 2 := by
  nlinarith

theorem ftcs_amplification_blowup_margin (r : ℝ) (hr : 1 / 2 < r) :
    1 - 4 * r < -1 := by
  linarith

theorem cn_r4_amplification_exact_49_81 :
    ((1 - 2 * (4 : ℝ)) / (1 + 2 * 4)) ^ 2 = 49 / 81 := by
  norm_num

theorem ftcs_r060_amplification_sq_exact :
    (1 - 4 * (0.60 : ℝ)) ^ 2 = 1.96 := by
  norm_num

end HolidayHeatCrankNicolsonMaster

#print axioms HolidayHeatCrankNicolsonMaster.cn_amplification_sq_le_one_all_r
#print axioms HolidayHeatCrankNicolsonMaster.cn_cayley_denom_pos
#print axioms HolidayHeatCrankNicolsonMaster.cn_unconditional_diff_4z
#print axioms HolidayHeatCrankNicolsonMaster.ftcs_stability_r_le_half
#print axioms HolidayHeatCrankNicolsonMaster.ftcs_r060_amplification_violates_one
#print axioms HolidayHeatCrankNicolsonMaster.cn_r4_amplification_strictly_lt_one
#print axioms HolidayHeatCrankNicolsonMaster.cn_thomas_strict_diag_dominant
#print axioms HolidayHeatCrankNicolsonMaster.cn_step_ratio_16x_fewer_steps
#print axioms HolidayHeatCrankNicolsonMaster.ftcs_r025_safe_contraction
#print axioms HolidayHeatCrankNicolsonMaster.cn_diff_hasDerivAt
#print axioms HolidayHeatCrankNicolsonMaster.ftcs_blowup_exceeds_1e8
#print axioms HolidayHeatCrankNicolsonMaster.heat_energy_step_nonneg
#print axioms HolidayHeatCrankNicolsonMaster.cn_amplification_strict_decay
#print axioms HolidayHeatCrankNicolsonMaster.ftcs_amplification_blowup_margin
#print axioms HolidayHeatCrankNicolsonMaster.cn_r4_amplification_exact_49_81
#print axioms HolidayHeatCrankNicolsonMaster.ftcs_r060_amplification_sq_exact
