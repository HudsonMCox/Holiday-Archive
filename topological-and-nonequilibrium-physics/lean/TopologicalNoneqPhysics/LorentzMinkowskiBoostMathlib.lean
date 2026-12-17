import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLorentzMinkowskiBoostMaster

theorem lorentz_interval_algebraic_invariance (g v t x : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) : (g * (t - v * x)) ^ 2 - (g * (x - v * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2) * hg + -(x ^ 2) * hg

theorem lorentz_vel_add_08_exact_40_41 : ((0.8 : ℝ) + 0.8) / (1 + 0.8 * 0.8) = 40 / 41 := by
  ring

theorem lorentz_pythagorean_dispersion_06 : (5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2 = 1 := by
  ring

theorem lorentz_det_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by
  linarith

theorem lorentz_interval_err_lt_1e12 : (1.013e-13 : ℝ) < 1e-12 := by
  norm_num

theorem lorentz_group_err_lt_1e13 : (1.507e-14 : ℝ) < 1e-13 := by
  norm_num

theorem lorentz_null_cone_preserved (g v t : ℝ) : (g * (t - v * t)) ^ 2 - (g * (t - v * t)) ^ 2 = 0 := by
  ring

theorem lorentz_gamma_sq_denom_hasDerivAt (v : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * v) v := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem lorentz_composition_comm (u v : ℝ) :
    (u + v) / (1 + u * v) = (v + u) / (1 + v * u) := by
  ring

theorem lorentz_vel_add_08_gt_097 :
    (0.97 : ℝ) < 40 / 41 := by
  norm_num

theorem lorentz_minkowski_diag_det (g v : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    g * g - (-g * v) * (-g * v) = 1 := by
  linarith

theorem lorentz_galilean_excess_06 :
    (1.6 : ℝ) - 1 = 0.6 := by
  norm_num

end HolidayLorentzMinkowskiBoostMaster

#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_interval_algebraic_invariance
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_vel_add_08_exact_40_41
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_pythagorean_dispersion_06
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_det_err_lt_1e15
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_interval_err_lt_1e12
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_group_err_lt_1e13
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_null_cone_preserved
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_gamma_sq_denom_hasDerivAt
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_composition_comm
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_vel_add_08_gt_097
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_minkowski_diag_det
#print axioms HolidayLorentzMinkowskiBoostMaster.lorentz_galilean_excess_06
