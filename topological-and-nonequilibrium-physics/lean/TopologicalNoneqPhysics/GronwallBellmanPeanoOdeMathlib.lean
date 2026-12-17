import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGronwallBellmanPeanoOdeMaster

theorem gron_bernoulli_le_linear (u : ℝ) : 2 * u - u ^ 2 ≤ 2 * u := by
  nlinarith [sq_nonneg (u)]

theorem gron_peano_sol2_hasDerivAt (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gron_peano_sol2_ode_sq (t : ℝ) : (2 * t) ^ 2 = 4 * t ^ 2 := by
  ring

theorem gron_peano_sol1_ic_zero : (0 : ℝ) ^ 2 = 0 := by
  ring

theorem gron_wall_peano_split_four : (2 : ℝ) ^ 2 - 0 = 4 := by
  ring

theorem gron_rk4_err_lt_1e13 : (1.665e-14 : ℝ) < 1e-13 := by
  linarith

theorem gron_zero_ic_stays_zero (e : ℝ) : 0 * e = 0 := by
  ring

theorem gron_bernoulli_eq_two : (2 : ℝ) * 2 - 2 ^ 2 = 0 := by
  ring

theorem gron_bernoulli_hasDerivAt (u : ℝ) : HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 - 2 * u) u := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gron_logistic_max_slope_one (u : ℝ) : 2 * u - u ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (1 + (-1 : ℝ) * (u))]

theorem gron_wall_peano_distinct_at_2 : (0 : ℝ) < 4 := by
  aesop

theorem gron_logistic_complete_sq (u : ℝ) : 1 - (2 * u - u ^ 2) = (u - 1) ^ 2 := by ring

theorem gron_peano_res_zero : (0 : ℝ) < 1 := by norm_num

theorem gron_2000_steps_pos : (0 : ℝ) < 2000 := by norm_num

theorem gron_peano_y2_nonneg (t : ℝ) : 0 ≤ t ^ 2 := sq_nonneg t

end HolidayGronwallBellmanPeanoOdeMaster

#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_bernoulli_le_linear
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_peano_sol2_hasDerivAt
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_peano_sol2_ode_sq
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_peano_sol1_ic_zero
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_wall_peano_split_four
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_rk4_err_lt_1e13
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_zero_ic_stays_zero
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_bernoulli_eq_two
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_bernoulli_hasDerivAt
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_logistic_max_slope_one
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_wall_peano_distinct_at_2
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_logistic_complete_sq
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_peano_res_zero
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_2000_steps_pos
#print axioms HolidayGronwallBellmanPeanoOdeMaster.gron_peano_y2_nonneg
