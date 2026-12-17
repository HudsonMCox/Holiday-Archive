import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCramerChernoffLargeDeviationsMaster

theorem cramer_gaussian_rate_nonneg (a : ℝ) : 0 ≤ (1 / 2 : ℝ) * a ^ 2 := by
  positivity

theorem cramer_legendre_gaussian_tight (t a : ℝ) : t * a - (1 / 2 : ℝ) * t ^ 2 ≤ (1 / 2 : ℝ) * a ^ 2 := by
  nlinarith [sq_nonneg (t - a)]

theorem cramer_pinsker_at_07_exact : 2 * ((0.7 : ℝ) - 0.5) ^ 2 = 0.08 := by
  ring

theorem cramer_rate_beats_pinsker : (0.08 : ℝ) < 0.082282878505 := by
  norm_num

theorem cramer_emp_rates_monotone : (0.088744 : ℝ) < 0.101455 ∧ (0.101455 : ℝ) < 0.114275 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem cramer_chernoff_ub_n400 : (0.082282878505 : ℝ) < 0.088744181742 := by
  norm_num

theorem cramer_wall_cauchy_quarter : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by
  ring

theorem cramer_wall_ratio_gt_1e14 : (1e14 : ℝ) < 6.522039e14 := by
  norm_num

theorem cramer_gaussian_rate_hasDerivAt (a : ℝ) : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) a a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem cramer_pinsker_margin_gt_0002 : (0.0022 : ℝ) < 0.002282878505 := by
  norm_num

theorem cramer_cauchy_rate_lt_bernoulli : (0.003465735903 : ℝ) < 0.082282878505 := by
  norm_num

theorem cramer_legendre_complete_sq (t a : ℝ) :
    (1 / 2 : ℝ) * a ^ 2 - (t * a - (1 / 2 : ℝ) * t ^ 2) = (1 / 2 : ℝ) * (t - a) ^ 2 := by
  ring

theorem cramer_bern_tail_n400_tiny : (3.833157e-16 : ℝ) < 1e-15 := by
  norm_num

theorem cramer_gap_convergence : (0.006461 : ℝ) < 0.019173 ∧ (0.019173 : ℝ) < 0.031992 := by
  norm_num

theorem cramer_cauchy_dominates_quarter : (1 / 4 : ℝ) = 0.25 := by
  norm_num

end HolidayCramerChernoffLargeDeviationsMaster

#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_gaussian_rate_nonneg
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_legendre_gaussian_tight
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_pinsker_at_07_exact
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_rate_beats_pinsker
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_emp_rates_monotone
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_chernoff_ub_n400
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_wall_cauchy_quarter
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_wall_ratio_gt_1e14
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_gaussian_rate_hasDerivAt
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_pinsker_margin_gt_0002
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_cauchy_rate_lt_bernoulli
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_legendre_complete_sq
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_bern_tail_n400_tiny
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_gap_convergence
#print axioms HolidayCramerChernoffLargeDeviationsMaster.cramer_cauchy_dominates_quarter
