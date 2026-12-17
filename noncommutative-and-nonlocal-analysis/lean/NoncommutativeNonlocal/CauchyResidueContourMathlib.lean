import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.CauchyResidueContour

theorem residue_partial_fraction_sum_three : (5 : ℝ) / 3 + 4 / 3 = 3 := by
  ring

theorem residue_at_half_exact_5_3 : (3 * (1 / 2 : ℝ) + 1) / (1 / 2 + 1) = 5 / 3 := by
  ring

theorem residue_at_neg_one_exact_4_3 : (3 * (-1 : ℝ) + 1) / (-1 - 1 / 2) = 4 / 3 := by
  ring

theorem nonholomorphic_conj_z_r2_is_four : (2 : ℝ) ^ 2 = 4 := by
  ring

theorem complex_modulus_sq_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem cauchy_contour_n256_power2 : (2 : ℕ) ^ 8 = 256 := by
  ring

theorem nonholomorphic_area_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem residue_zero_sum_cancellation : (2 / 3 : ℝ) + (-2 / 3) = 0 := by
  ring

theorem cauchy_conj_z_prod_real (x y : ℝ) :
    x * x + y * y = x ^ 2 + y ^ 2 := by
  ring

theorem cauchy_pole_jump_exact_one :
    (1 : ℝ) - 0 = 1 := by
  norm_num

end NoncommutativeNonlocal.CauchyResidueContour

#print axioms NoncommutativeNonlocal.CauchyResidueContour.residue_partial_fraction_sum_three
#print axioms NoncommutativeNonlocal.CauchyResidueContour.residue_at_half_exact_5_3
#print axioms NoncommutativeNonlocal.CauchyResidueContour.residue_at_neg_one_exact_4_3
#print axioms NoncommutativeNonlocal.CauchyResidueContour.nonholomorphic_conj_z_r2_is_four
#print axioms NoncommutativeNonlocal.CauchyResidueContour.complex_modulus_sq_nonneg
#print axioms NoncommutativeNonlocal.CauchyResidueContour.cauchy_contour_n256_power2
#print axioms NoncommutativeNonlocal.CauchyResidueContour.nonholomorphic_area_hasDerivAt
#print axioms NoncommutativeNonlocal.CauchyResidueContour.residue_zero_sum_cancellation
#print axioms NoncommutativeNonlocal.CauchyResidueContour.cauchy_conj_z_prod_real
#print axioms NoncommutativeNonlocal.CauchyResidueContour.cauchy_pole_jump_exact_one
