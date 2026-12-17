import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayTuringGrayScottDiffusionMaster

theorem turing_ode_hurwitz_trace_neg : (0.8 : ℝ) + (-1.0) = -0.2 ∧ (-0.2 : ℝ) < 0 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem turing_ode_hurwitz_det_pos : (0.8 : ℝ) * (-1.0) - 1.0 * (-1.8) = 1 := by
  nlinarith

theorem turing_det_qstar_exact_neg_409_120 : 30 * (23 / 60 : ℝ) ^ 2 - 23 * (23 / 60) + 1 = -409 / 120 := by
  ring

theorem turing_det_qstar_strictly_neg : (-409 / 120 : ℝ) < 0 := by
  nlinarith

theorem turing_growth_strictly_pos : (0.27 : ℝ) < 0.275775 := by
  norm_num

theorem turing_equal_diff_det_always_pos (q : ℝ) (hq : 0 ≤ q) : 0 < q ^ 2 + 0.2 * q + 1 := by
  nlinarith

theorem turing_equal_diff_trace_always_neg (q : ℝ) (hq : 0 ≤ q) : -0.2 - 2 * q < 0 := by
  nlinarith

theorem turing_ratio_30_exceeds_dcrit : (8.567627 : ℝ) < 30 := by
  linarith

theorem turing_dispersion_poly_hasDerivAt (q : ℝ) : HasDerivAt (fun t : ℝ => 30 * t ^ 2 - 23 * t + 1) (60 * q - 23) q := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem turing_steady_state_exact : (0.1 : ℝ) + 0.9 = 1 ∧ (0.9 : ℝ) / (1 : ℝ) ^ 2 = 0.9 := by
  simp_all; ring

theorem turing_qstar_zero_deriv : (60 : ℝ) * (23 / 60) - 23 = 0 := by
  ring

theorem turing_equal_diff_max_re_neg_01 : (-0.1 : ℝ) < 0 := by
  norm_num

theorem turing_qstar_pos :
    (0 : ℝ) < 23 / 60 := by
  norm_num

theorem turing_growth_exceeds_quarter :
    (1 / 4 : ℝ) < 0.275775 := by
  norm_num

theorem turing_ode_damping_gap_gt_037 :
    (0.37 : ℝ) < 0.275775 - (-0.1) := by
  norm_num

theorem turing_dcrit_bracket :
    (8.56 : ℝ) < 8.567627 ∧ (8.567627 : ℝ) < 8.57 := by
  constructor <;> norm_num

end HolidayTuringGrayScottDiffusionMaster

#print axioms HolidayTuringGrayScottDiffusionMaster.turing_ode_hurwitz_trace_neg
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_ode_hurwitz_det_pos
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_det_qstar_exact_neg_409_120
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_det_qstar_strictly_neg
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_growth_strictly_pos
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_equal_diff_det_always_pos
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_equal_diff_trace_always_neg
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_ratio_30_exceeds_dcrit
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_dispersion_poly_hasDerivAt
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_steady_state_exact
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_qstar_zero_deriv
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_equal_diff_max_re_neg_01
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_qstar_pos
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_growth_exceeds_quarter
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_ode_damping_gap_gt_037
#print axioms HolidayTuringGrayScottDiffusionMaster.turing_dcrit_bracket
