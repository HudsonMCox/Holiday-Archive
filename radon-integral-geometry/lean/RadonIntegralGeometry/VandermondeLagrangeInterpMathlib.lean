import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.VandermondeLagrangeInterp

theorem vand_3x3_det_product_exact (a b c : ℝ) : (b * c ^ 2 - c * b ^ 2) - (a * c ^ 2 - c * a ^ 2) + (a * b ^ 2 - b * a ^ 2) = (b - a) * (c - a) * (c - b) := by
  ring

theorem vand_lagrange_2pt_partition_one (x a b : ℝ) (hab : a ≠ b) : (x - b) / (a - b) + (x - a) / (b - a) = 1 := by
  field_simp; ring

theorem vand_duplicate_node_det_zero (a c : ℝ) : (a - a) * (c - a) * (c - a) = 0 := by
  ring

theorem vand_6nodes_15_pairs : (6 : ℕ) * 5 / 2 = 15 := by
  ring

theorem vand_monomial_p5_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem vand_distinct_sq_pos (a b : ℝ) (h : a ≠ b) : 0 < (b - a) ^ 2 := by
  positivity

theorem vand_2x2_det_exact (a b : ℝ) :
    1 * b - 1 * a = b - a := by
  ring

theorem vand_3x3_distinct_nonzero (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b - a) * (c - a) * (c - b) ≠ 0 := by
  have h1 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h2 : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
  have h3 : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbc)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

end RadonIntegralGeometry.VandermondeLagrangeInterp

#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_3x3_det_product_exact
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_lagrange_2pt_partition_one
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_duplicate_node_det_zero
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_6nodes_15_pairs
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_monomial_p5_hasDerivAt
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_distinct_sq_pos
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_2x2_det_exact
#print axioms RadonIntegralGeometry.VandermondeLagrangeInterp.vand_3x3_distinct_nonzero
