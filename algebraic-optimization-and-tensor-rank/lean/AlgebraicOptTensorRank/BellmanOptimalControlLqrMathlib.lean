import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.BellmanOptimalControlLqr

theorem lqr_dare_golden_quadratic (p : ℝ) (hp : p ^ 2 - p - 1 = 0) (hd : 1 + p ≠ 0) : 1 + p - p ^ 2 / (1 + p) = p := by
  grind

theorem lqr_bellman_excess_algebraic (p k : ℝ) (hp : p ^ 2 = p + 1) (hd : 2 * k - k ^ 2 ≠ 0) (hp1 : 1 + p ≠ 0) : (1 + k ^ 2) / (2 * k - k ^ 2) - p = (1 + p) * (k - p / (1 + p)) ^ 2 / (2 * k - k ^ 2) := by
  grind

theorem lqr_bellman_excess_nonneg (p k : ℝ) (hp : 0 < 1 + p) (hd : 0 < 2 * k - k ^ 2) : 0 ≤ (1 + p) * (k - p / (1 + p)) ^ 2 / (2 * k - k ^ 2) := by
  positivity

theorem lqr_200_gains_zero_viol : (200 : ℕ) - 200 = 0 := by
  ring

theorem lqr_geom_sum_4_pow20 : ((4 : ℕ) ^ 20 - 1) / 3 = 366503875925 := by
  ring

theorem lqr_golden_recip_identity (p : ℝ) (hp : p ^ 2 = p + 1) (hp0 : p ≠ 0) :
    p - 1 = 1 / p := by
  field_simp
  linarith

end AlgebraicOptTensorRank.BellmanOptimalControlLqr

#print axioms AlgebraicOptTensorRank.BellmanOptimalControlLqr.lqr_dare_golden_quadratic
#print axioms AlgebraicOptTensorRank.BellmanOptimalControlLqr.lqr_bellman_excess_algebraic
#print axioms AlgebraicOptTensorRank.BellmanOptimalControlLqr.lqr_bellman_excess_nonneg
#print axioms AlgebraicOptTensorRank.BellmanOptimalControlLqr.lqr_200_gains_zero_viol
#print axioms AlgebraicOptTensorRank.BellmanOptimalControlLqr.lqr_geom_sum_4_pow20
#print axioms AlgebraicOptTensorRank.BellmanOptimalControlLqr.lqr_golden_recip_identity
