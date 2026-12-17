import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.CramerChernoffLargeDeviations

theorem cramer_gaussian_rate_nonneg (a : ℝ) : 0 ≤ (1 / 2 : ℝ) * a ^ 2 := by
  positivity

theorem cramer_legendre_gaussian_tight (t a : ℝ) : t * a - (1 / 2 : ℝ) * t ^ 2 ≤ (1 / 2 : ℝ) * a ^ 2 := by
  nlinarith [sq_nonneg (t - a)]

theorem cramer_wall_cauchy_quarter : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by
  ring

theorem cramer_gaussian_rate_hasDerivAt (a : ℝ) : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) a a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem cramer_legendre_complete_sq (t a : ℝ) :
    (1 / 2 : ℝ) * a ^ 2 - (t * a - (1 / 2 : ℝ) * t ^ 2) = (1 / 2 : ℝ) * (t - a) ^ 2 := by
  ring

end OptimalTransportInfoGeom.CramerChernoffLargeDeviations

#print axioms OptimalTransportInfoGeom.CramerChernoffLargeDeviations.cramer_gaussian_rate_nonneg
#print axioms OptimalTransportInfoGeom.CramerChernoffLargeDeviations.cramer_legendre_gaussian_tight
#print axioms OptimalTransportInfoGeom.CramerChernoffLargeDeviations.cramer_wall_cauchy_quarter
#print axioms OptimalTransportInfoGeom.CramerChernoffLargeDeviations.cramer_gaussian_rate_hasDerivAt
#print axioms OptimalTransportInfoGeom.CramerChernoffLargeDeviations.cramer_legendre_complete_sq
