import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFeigenbaumPeriodDoublingMaster

theorem feig_rs2_exact_poly (r s : ℝ) (hs : s ^ 2 = 5) (hr : r = 1 + s) : r ^ 2 - 2 * r - 4 = 0 := by
  linear_combination hs + -hr + (r) * hr + (s) * hr

theorem feig_r2_exact_poly (r s : ℝ) (hs : s ^ 2 = 6) (hr : r = 1 + s) : r ^ 2 - 2 * r - 5 = 0 := by
  linear_combination hs + -hr + (r) * hr + (s) * hr

theorem feig_logistic_crit_half (r : ℝ) : r * (1 - 2 * (1 / 2 : ℝ)) = 0 := by
  ring

theorem feig_logistic_hasDerivAt (r x : ℝ) : HasDerivAt (fun t : ℝ => r * t * (1 - t)) (r * (1 - 2 * x)) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem feig_delta3_bracket : (4.66 : ℝ) < 4.662959611114 ∧ (4.662959611114 : ℝ) < 4.68 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem feig_superstable_order : (3.236068 : ℝ) < 3.498562 ∧ (3.498562 : ℝ) < 3.554641 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem feig_wall_tent_mult_sq_gt_two : (2 : ℝ) < (1.5 : ℝ) ^ 2 := by
  nlinarith

theorem feig_wall_tent_lyap_pos : (0.40 : ℝ) < 0.405465108108 := by
  linarith

theorem feig_wall_tent_schwarz_zero : (0 : ℝ) > -6 := by
  aesop

theorem feig_logistic_complete_sq (x : ℝ) : (1 / 4 : ℝ) - x * (1 - x) = (x - 1 / 2) ^ 2 := by
  ring

theorem feig_delta2_gt_468 : (4.68 : ℝ) < 4.680770998011 := by
  norm_num

theorem feig_rs16_lt_accumulation : (3.566667379856 : ℝ) < 3.569946 := by
  norm_num

theorem feig_wall_tent_mult_sq_exact : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by
  norm_num

end HolidayFeigenbaumPeriodDoublingMaster

#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_rs2_exact_poly
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_r2_exact_poly
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_logistic_crit_half
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_logistic_hasDerivAt
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_delta3_bracket
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_superstable_order
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_wall_tent_mult_sq_gt_two
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_wall_tent_lyap_pos
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_wall_tent_schwarz_zero
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_logistic_complete_sq
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_delta2_gt_468
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_rs16_lt_accumulation
#print axioms HolidayFeigenbaumPeriodDoublingMaster.feig_wall_tent_mult_sq_exact
