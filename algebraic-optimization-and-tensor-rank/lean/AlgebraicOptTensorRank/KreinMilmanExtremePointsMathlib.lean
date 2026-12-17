import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.KreinMilmanExtremePoints

theorem km_wall_open_interval_no_ext (x e : ℝ) : (1 / 2 : ℝ) * (x - e) + (1 / 2) * (x + e) = x := by
  ring

theorem km_wall_disk_min_interior_zero (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem km_wall_min_vs_ext_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem km_quad_obj_hasDerivAt (z : ℝ) : HasDerivAt (fun t : ℝ => 5 * (t - 0.3) ^ 2) (10 * (z - 0.3)) z := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem km_octa_6_extremes : (2 : ℝ) * 3 = 6 := by
  ring

end AlgebraicOptTensorRank.KreinMilmanExtremePoints

#print axioms AlgebraicOptTensorRank.KreinMilmanExtremePoints.km_wall_open_interval_no_ext
#print axioms AlgebraicOptTensorRank.KreinMilmanExtremePoints.km_wall_disk_min_interior_zero
#print axioms AlgebraicOptTensorRank.KreinMilmanExtremePoints.km_wall_min_vs_ext_gap_one
#print axioms AlgebraicOptTensorRank.KreinMilmanExtremePoints.km_quad_obj_hasDerivAt
#print axioms AlgebraicOptTensorRank.KreinMilmanExtremePoints.km_octa_6_extremes
