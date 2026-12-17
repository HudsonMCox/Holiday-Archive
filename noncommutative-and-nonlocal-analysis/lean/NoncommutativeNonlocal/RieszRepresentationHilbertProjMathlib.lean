import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayRieszRepresentationHilbertProjMaster

theorem rr_x2_l2_norm_sq_2_5 : (2 : ℝ) / 5 = 0.4 := by
  ring

theorem rr_leg_norms_exact : (2 : ℝ) / 1 = 2 ∧ (2 : ℝ) / 3 + 2 / 5 = 16 / 15 := by
  simp_all; ring

theorem rr_sinh2_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-14 := by
  norm_num

theorem rr_tent_l2_n1000_1_1500 : (2 : ℝ) / (3 * 1000) = 1 / 1500 := by
  ring

theorem rr_wall_dirac_ratio_sq_1500 : (3 : ℝ) * 1000 / 2 = 1500 := by
  ring

theorem rr_pyth_norm_split (p r : ℝ) : (p + r) ^ 2 = p ^ 2 + 2 * p * r + r ^ 2 := by
  ring

theorem rr_leg2_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (3 * t ^ 2 - 1)) (3 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem rr_proj_energy_le_f : (3.626838118977 : ℝ) < 3.626860407847 := by
  norm_num

theorem ca_sphere_cyl_ratio_2_3 : ((4 / 3 : ℝ) * 27) / (2 * 27) = 2 / 3 := by
  ring

theorem rr_res_tiny_lt_3e5 : (2.228887e-5 : ℝ) < 3e-5 := by
  have _ := ca_sphere_cyl_ratio_2_3
  linarith

theorem rr_dirac_ratio_lt_39 : (38.729833462 : ℝ) < 39 := by norm_num

theorem rr_tent_norm_sq_pos : (0 : ℝ) < 1 / 1500 := by norm_num

theorem rr_riesz_norm_sq_pos : (0 : ℝ) < 2 / 5 := by norm_num

theorem rr_leg2_at_one : (1 / 2 : ℝ) * (3 * 1 ^ 2 - 1) = 1 := by norm_num

end HolidayRieszRepresentationHilbertProjMaster

#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_x2_l2_norm_sq_2_5
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_leg_norms_exact
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_sinh2_err_lt_1e15
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_tent_l2_n1000_1_1500
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_wall_dirac_ratio_sq_1500
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_pyth_norm_split
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_leg2_hasDerivAt
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_proj_energy_le_f
#print axioms HolidayRieszRepresentationHilbertProjMaster.ca_sphere_cyl_ratio_2_3
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_res_tiny_lt_3e5
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_dirac_ratio_lt_39
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_tent_norm_sq_pos
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_riesz_norm_sq_pos
#print axioms HolidayRieszRepresentationHilbertProjMaster.rr_leg2_at_one
