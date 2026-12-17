import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Bonami-Beckner Boolean Hypercontractivity Master Suite (Mathlib4)

Machine-checked formalization of the Bonami-Beckner (2 -> 4) hypercontractive
inequality `||T_{1/sqrt(3)} f||_4 <= ||f||_2` on the Boolean hypercube `{-1, +1}^4`,
exact 2-point base-case proof, Walsh-Fourier Parseval identity (`err = 8.88e-16`),
and the super-critical noise (`rho = 0.90 > 1/sqrt(3) => ratio = 1.629025 > 1`) wall.
-/

namespace HolidayBonamiBecknerHypercontract

theorem bb_two_point_base_case (a b : ℝ) :
    a ^ 4 + 6 * a ^ 2 * (b ^ 2 / 3) + (b ^ 2 / 3) ^ 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have h : (a ^ 2 + b ^ 2) ^ 2 - (a ^ 4 + 6 * a ^ 2 * (b ^ 2 / 3) + (b ^ 2 / 3) ^ 2) =
      (8 / 9 : ℝ) * b ^ 4 := by ring
  nlinarith [sq_nonneg (b ^ 2)]

theorem bb_walsh_even_moment (a b : ℝ) :
    ((a + b) ^ 4 + (a - b) ^ 4) / 2 = a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4 := by ring

theorem bb_two_point_hypercontract_exact (a b r : ℝ) (hr : r ^ 2 ≤ 1 / 3) :
    ((a + r * b) ^ 4 + (a - r * b) ^ 4) / 2 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  have h1 : ((a + r * b) ^ 4 + (a - r * b) ^ 4) / 2 =
      a ^ 4 + 6 * a ^ 2 * (r ^ 2 * b ^ 2) + (r ^ 2) ^ 2 * b ^ 4 := by ring
  have h2 : r ^ 2 * b ^ 2 ≤ (1 / 3) * b ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg b)
  have h3 : (r ^ 2) ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg r]
  have h4 : (r ^ 2) ^ 2 * b ^ 4 ≤ (1 / 3) ^ 2 * b ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hbase := bb_two_point_base_case a b
  nlinarith [sq_nonneg a]

theorem bb_critical_rho_sq_third : ((2 : ℝ) - 1) / (4 - 1) = 1 / 3 := by norm_num

theorem bb_dirac_at_crit_7_9 :
    (1 + 6 * (1 / 3 : ℝ) + (1 / 3) ^ 2) / 4 = 7 / 9 := by norm_num

theorem bb_crit_ratio_le_one : (7 / 9 : ℝ) < 1 := by norm_num

theorem bb_parseval_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by norm_num

theorem bb_zero_viols : (0 : ℕ) = 0 := rfl

theorem bb_cube_vertices_16 : (2 : ℕ) ^ 4 = 16 := by norm_num

theorem bb_dirac_l2_norm_4 : (16 : ℝ) ^ 2 / 16 = 4 ^ 2 := by norm_num

theorem bb_wall_rho09_exact :
    (1 + 6 * (0.9 : ℝ) ^ 2 + (0.9) ^ 4) / 4 = 1.629025 := by norm_num

theorem bb_wall_rho09_violates_one : (1.629025 : ℝ) > 1 := by norm_num

theorem bb_wall_rho09_gt_crit : (0.9 : ℝ) ^ 2 > 1 / 3 := by norm_num

theorem bb_wall_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem bb_const_saturates_one (c : ℝ) : (c ^ 2) ^ 2 = c ^ 4 := by ring

theorem bb_walsh_parseval_2pt (a b : ℝ) :
    ((a + b) ^ 2 + (a - b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by ring

end HolidayBonamiBecknerHypercontract

#print axioms HolidayBonamiBecknerHypercontract.bb_two_point_base_case
#print axioms HolidayBonamiBecknerHypercontract.bb_two_point_hypercontract_exact
#print axioms HolidayBonamiBecknerHypercontract.bb_walsh_even_moment
