import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPellContinuedFractionMaster

theorem brahmagupta_pell_composition (x1 y1 x2 y2 D : ℝ) : (x1 * x2 + D * y1 * y2) ^ 2 - D * (x1 * y2 + y1 * x2) ^ 2 = (x1 ^ 2 - D * y1 ^ 2) * (x2 ^ 2 - D * y2 ^ 2) := by
  ring

theorem pell_unit_doubling_preserves_one (x y D : ℝ) (h : x ^ 2 - D * y ^ 2 = 1) : (x ^ 2 + D * y ^ 2) ^ 2 - D * (2 * x * y) ^ 2 = 1 := by
  ring_nf at *
  nlinarith

theorem pell_d13_fundamental_exact : (649 : ℤ) ^ 2 - 13 * 180 ^ 2 = 1 := by
  ring

theorem pell_d29_fundamental_exact : (9801 : ℤ) ^ 2 - 29 * 1820 ^ 2 = 1 := by
  ring

theorem pell_d61_bhaskara_exact : (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by
  ring

theorem pell_square_d_factorization (x y k : ℝ) : x ^ 2 - (k ^ 2) * y ^ 2 = (x - k * y) * (x + k * y) := by
  ring

theorem cf_convergent_det_step (p0 p1 q0 q1 a : ℝ) : (a * p1 + p0) * q1 - p1 * (a * q1 + q0) = -(p1 * q0 - p0 * q1) := by
  ring

theorem pell_neg_unit_squares_to_pos (x y D : ℝ) (h : x ^ 2 - D * y ^ 2 = -1) : (x ^ 2 + D * y ^ 2) ^ 2 - D * (2 * x * y) ^ 2 = 1 := by
  ring_nf at *
  nlinarith

theorem hurwitz_constant_sq_inv_five : (0.4472 : ℝ) ^ 2 < 1 / 5 := by
  nlinarith

theorem pell_d2_fundamental_3_2 : (3 : ℤ) ^ 2 - 2 * 2 ^ 2 = 1 := by
  ring

theorem pell_d3_fundamental_2_1 : (2 : ℤ) ^ 2 - 3 * 1 ^ 2 = 1 := by
  ring

theorem pell_inverse_conjugate_product (x y D : ℝ) (hD : 0 ≤ D) (h : x ^ 2 - D * y ^ 2 = 1) :
    (x - y * Real.sqrt D) * (x + y * Real.sqrt D) = 1 := by
  have hs : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  nlinarith

theorem pell_d3_mod3_no_neg_one (x y : ℤ) :
    x ^ 2 - 3 * y ^ 2 ≠ -1 := by
  intro h
  have hmod : (x ^ 2 - 3 * y ^ 2) % 3 = (-1 : ℤ) % 3 := congrArg (· % 3) h
  have h1 : (x ^ 2 - 3 * y ^ 2) % 3 = x ^ 2 % 3 := by omega
  have h2 : (-1 : ℤ) % 3 = 2 := by norm_num
  rw [h1, h2] at hmod
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with h0 | h1' | h2'
  · have : x ^ 2 % 3 = 0 := by
      have : x = 3 * (x / 3) := by omega
      rw [this]; ring_nf; omega
    omega
  · have : x ^ 2 % 3 = 1 := by
      have : x = 3 * (x / 3) + 1 := by omega
      rw [this]; ring_nf; omega
    omega
  · have : x ^ 2 % 3 = 1 := by
      have : x = 3 * (x / 3) + 2 := by omega
      rw [this]; ring_nf; omega
    omega

theorem pell_square_d_zero_y_forced (x y k : ℤ) (hk : 1 ≤ k) (hy : 1 ≤ y) (h : x ^ 2 - k ^ 2 * y ^ 2 = 1) :
    False := by
  have hfac : (x - k * y) * (x + k * y) = 1 := by nlinarith
  have hky : 1 ≤ k * y := by nlinarith
  have hcases : (x - k * y = 1 ∧ x + k * y = 1) ∨ (x - k * y = -1 ∧ x + k * y = -1) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hfac with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith

theorem cf_convergent_two_step_det (p0 p1 q0 q1 a b : ℝ) :
    let p2 := a * p1 + p0
    let q2 := a * q1 + q0
    (b * p2 + p1) * q2 - p2 * (b * q2 + q1) = p1 * q0 - p0 * q1 := by
  ring

end HolidayPellContinuedFractionMaster

#print axioms HolidayPellContinuedFractionMaster.brahmagupta_pell_composition
#print axioms HolidayPellContinuedFractionMaster.pell_unit_doubling_preserves_one
#print axioms HolidayPellContinuedFractionMaster.pell_d13_fundamental_exact
#print axioms HolidayPellContinuedFractionMaster.pell_d29_fundamental_exact
#print axioms HolidayPellContinuedFractionMaster.pell_d61_bhaskara_exact
#print axioms HolidayPellContinuedFractionMaster.pell_square_d_factorization
#print axioms HolidayPellContinuedFractionMaster.cf_convergent_det_step
#print axioms HolidayPellContinuedFractionMaster.pell_neg_unit_squares_to_pos
#print axioms HolidayPellContinuedFractionMaster.hurwitz_constant_sq_inv_five
#print axioms HolidayPellContinuedFractionMaster.pell_d2_fundamental_3_2
#print axioms HolidayPellContinuedFractionMaster.pell_d3_fundamental_2_1
#print axioms HolidayPellContinuedFractionMaster.pell_inverse_conjugate_product
#print axioms HolidayPellContinuedFractionMaster.pell_d3_mod3_no_neg_one
#print axioms HolidayPellContinuedFractionMaster.pell_square_d_zero_y_forced
#print axioms HolidayPellContinuedFractionMaster.cf_convergent_two_step_det
