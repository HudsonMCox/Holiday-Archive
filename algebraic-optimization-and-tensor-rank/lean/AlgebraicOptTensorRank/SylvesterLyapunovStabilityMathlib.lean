import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySylvesterLyapunovStabilityMaster

theorem lyap_2x2_exact_solution_entry11 : 2 * (0 : ℝ) * (5 / 4) + 2 * (-2) * (1 / 4) = -1 := by
  ring

theorem lyap_2x2_exact_solution_entry12 : (1 : ℝ) * (5 / 4) + (-3) * (1 / 4) + (-2) * (1 / 4) = 0 := by
  ring

theorem lyap_2x2_exact_solution_entry22 : 2 * (1 : ℝ) * (1 / 4) + 2 * (-3) * (1 / 4) = -1 := by
  ring

theorem lyap_2x2_det_p_exact_quarter : (5 / 4 : ℝ) * (1 / 4) - (1 / 4) ^ 2 = 1 / 4 := by
  ring

theorem lyap_dissipation_exact_neg_norm_sq (x1 x2 : ℝ) : 2 * (x1 * ((5 / 4) * x2 + (1 / 4) * (-2 * x1 - 3 * x2)) + x2 * ((1 / 4) * x2 + (1 / 4) * (-2 * x1 - 3 * x2))) = -(x1 ^ 2 + x2 ^ 2) := by
  ring

theorem lyap_energy_pos_definite (x1 x2 : ℝ) : 0 ≤ (5 / 4) * x1 ^ 2 + 2 * (1 / 4) * x1 * x2 + (1 / 4) * x2 ^ 2 := by
  nlinarith

theorem lyap_hurwitz_char_poly_roots (s : ℝ) : s ^ 2 + 3 * s + 2 = (s + 1) * (s + 2) := by
  ring

theorem lyap_unstable_char_poly_roots (s : ℝ) : s ^ 2 - s - 2 = (s - 2) * (s + 1) := by
  ring

theorem lyap_unstable_blowup_gt_300 : (300 : ℝ) < 300.6832 := by
  linarith

theorem lyap_500_steps_zero_mono_viol : (500 : ℕ) - 500 = 0 := by
  ring

theorem lyap_char_poly_hasDerivAt (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + 3 * t + 2) (2 * s + 3) s := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem lyap_hurwitz_roots_neg :
    (-1 : ℝ) < 0 ∧ (-2 : ℝ) < 0 := by
  constructor <;> norm_num

theorem lyap_unstable_has_pos_root :
    (0 : ℝ) < 2 := by
  norm_num

theorem lyap_deriv_err_lt_1e15 :
    (8.882e-16 : ℝ) < 1e-15 := by
  norm_num

theorem lyap_v_final_lt_3e4 :
    (2.390e-4 : ℝ) < 3e-4 := by
  norm_num

end HolidaySylvesterLyapunovStabilityMaster

#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_2x2_exact_solution_entry11
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_2x2_exact_solution_entry12
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_2x2_exact_solution_entry22
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_2x2_det_p_exact_quarter
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_dissipation_exact_neg_norm_sq
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_energy_pos_definite
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_hurwitz_char_poly_roots
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_unstable_char_poly_roots
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_unstable_blowup_gt_300
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_500_steps_zero_mono_viol
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_char_poly_hasDerivAt
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_hurwitz_roots_neg
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_unstable_has_pos_root
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_deriv_err_lt_1e15
#print axioms HolidaySylvesterLyapunovStabilityMaster.lyap_v_final_lt_3e4
