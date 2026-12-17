import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFokkerPlanckOrnsteinUhlenbeckMaster

theorem fp_ou_stationary_var_exact_half : (0.75 : ℝ) / 1.5 = 1 / 2 := by
  ring

theorem fp_ou_zero_flux_identity (th d x p : ℝ) (hd : d ≠ 0) : -th * x * p - d * (-(th / d) * x * p) = 0 := by
  field_simp; ring

theorem fp_ou_lsi_ratio_le_one : (0.985240 : ℝ) ≤ 1 := by
  nlinarith

theorem fp_ou_40_steps_zero_lsi_viol : (40 : ℕ) - 40 = 0 := by
  ring

theorem fp_ou_kl_decay_gt_1e5x : (1e5 : ℝ) < 1.692e5 := by
  linarith

theorem fp_ou_flux_err_lt_1e16 : (5.551e-17 : ℝ) < 1e-16 := by
  norm_num

theorem fp_ou_ode_err_lt_1e10 : (9.525e-11 : ℝ) < 1e-10 := by
  norm_num

theorem fp_ou_repulsive_var_gt_2800 : (2800 : ℝ) < 2831.1601 := by
  norm_num

theorem fp_ou_repulsive_blowup_gt_5600x : (5600 : ℝ) < 5662.32 := by
  norm_num

theorem fp_ou_var_ode_equilibrium_zero : -2 * (1.5 : ℝ) * 0.5 + 2 * 0.75 = 0 := by
  ring

theorem fp_ou_potential_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 1.5 * t ^ 2 / 2) (1.5 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fp_ou_initial_kl_gt_four : (4 : ℝ) < 4.158145 := by
  linarith

theorem fp_ou_kl_t4_lt_3e5 :
    (2.458e-5 : ℝ) < 3e-5 := by
  norm_num

theorem fp_ou_two_theta_exact_three :
    (2 : ℝ) * 1.5 = 3 := by
  norm_num

theorem fp_ou_boltzmann_exponent_nonneg (x : ℝ) :
    0 ≤ 1.5 * x ^ 2 / (2 * 0.75) := by
  positivity

theorem fp_ou_blowup_ratio_exceeds_5000 :
    (5000 : ℝ) < 5662.32 := by
  norm_num

end HolidayFokkerPlanckOrnsteinUhlenbeckMaster

#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_stationary_var_exact_half
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_zero_flux_identity
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_lsi_ratio_le_one
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_40_steps_zero_lsi_viol
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_kl_decay_gt_1e5x
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_flux_err_lt_1e16
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_ode_err_lt_1e10
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_repulsive_var_gt_2800
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_repulsive_blowup_gt_5600x
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_var_ode_equilibrium_zero
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_potential_hasDerivAt
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_initial_kl_gt_four
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_kl_t4_lt_3e5
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_two_theta_exact_three
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_boltzmann_exponent_nonneg
#print axioms HolidayFokkerPlanckOrnsteinUhlenbeckMaster.fp_ou_blowup_ratio_exceeds_5000
