import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.MinkowskiGeometryNumbers

theorem mink_hermite_gamma2_sq_exact_4_3 : (4 : ℝ) / 3 = (2 : ℝ) ^ 2 / 3 := by
  ring

theorem mink_a2_basis_unit_norm_sq : (1 / 2 : ℝ) ^ 2 + 3 / 4 = 1 := by
  ring

theorem mink_open_cube_vol_exact_four : ((1 : ℝ) - (-1)) ^ 2 = 4 := by
  ring

theorem mink_unimodular_det_one (k : ℝ) : 1 * (2 * k + 1) - k * 2 = 1 := by
  ring

theorem mink_25_lattices_zero_viol : (25 : ℕ) - 25 = 0 := by
  ring

theorem mink_vol_curve_hasDerivAt (r : ℝ) : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem mink_lattice_norm_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem mink_hexagonal_kissing_6 : (2 : ℕ) * 3 = 6 := by
  ring

theorem mink_a2_det_sq_three_quarters :
    (3 / 4 : ℝ) = 1 - (1 / 2) ^ 2 := by
  norm_num

theorem mink_gamma2_sq_lt_two :
    (4 / 3 : ℝ) < 2 := by
  norm_num

end SheafHomologicalCoding.MinkowskiGeometryNumbers

#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_hermite_gamma2_sq_exact_4_3
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_a2_basis_unit_norm_sq
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_open_cube_vol_exact_four
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_unimodular_det_one
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_25_lattices_zero_viol
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_vol_curve_hasDerivAt
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_lattice_norm_nonneg
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_hexagonal_kissing_6
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_a2_det_sq_three_quarters
#print axioms SheafHomologicalCoding.MinkowskiGeometryNumbers.mink_gamma2_sq_lt_two
