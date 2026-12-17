import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.GaussQuadraticReciprocity

theorem qr_pairs_below_200_count_990 : (45 : ℕ) * 44 / 2 = 990 := by
  ring

theorem qr_f101_half_qr_partition : (101 - 1 : ℕ) / 2 = 50 := by
  ring

theorem qr_jacobi_2_15_product_plus_one : (-1 : ℤ) * (-1) = 1 := by
  ring

theorem qr_second_supp_p7_p2_minus_1_div8 : ((7 : ℕ) ^ 2 - 1) / 8 = 6 := by
  ring

theorem qr_first_supp_p5_even_half : ((5 : ℕ) - 1) / 2 = 2 := by
  ring

theorem qr_first_supp_p7_odd_half : ((7 : ℕ) - 1) / 2 = 3 := by
  ring

theorem qr_reciprocity_exp_3_7_odd : ((3 - 1 : ℕ) / 2) * ((7 - 1) / 2) = 3 := by
  ring

theorem qr_reciprocity_exp_5_7_even : ((5 - 1 : ℕ) / 2) * ((7 - 1) / 2) = 6 := by
  ring

theorem qr_euler_criterion_sq_one (s : ℝ) (h : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  aesop

theorem qr_p2_minus_1_factor_identity (p : ℝ) : p ^ 2 - 1 = (p - 1) * (p + 1) := by
  ring

theorem qr_odd_square_mod8_witness (k : ℤ) : (2 * k + 1) ^ 2 - 1 = 4 * k * (k + 1) := by
  ring

theorem qr_odd_sq_minus_one_div8 (k : ℤ) :
    (2 * k + 1) ^ 2 - 1 = 4 * k * (k + 1) := by
  ring

theorem qr_f101_multiplicativity_pair_count :
    (100 : ℕ) * 100 = 10000 := by
  norm_num

theorem qr_legendre_3_7_reciprocity :
    (-1 : ℤ) * 1 = (-1) ^ 3 := by
  norm_num

theorem qr_legendre_5_7_reciprocity :
    (-1 : ℤ) * (-1) = (-1) ^ 6 := by
  norm_num

end RadonIntegralGeometry.GaussQuadraticReciprocity

#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_pairs_below_200_count_990
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_f101_half_qr_partition
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_jacobi_2_15_product_plus_one
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_second_supp_p7_p2_minus_1_div8
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_first_supp_p5_even_half
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_first_supp_p7_odd_half
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_reciprocity_exp_3_7_odd
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_reciprocity_exp_5_7_even
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_euler_criterion_sq_one
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_p2_minus_1_factor_identity
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_odd_square_mod8_witness
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_odd_sq_minus_one_div8
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_f101_multiplicativity_pair_count
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_legendre_3_7_reciprocity
#print axioms RadonIntegralGeometry.GaussQuadraticReciprocity.qr_legendre_5_7_reciprocity
