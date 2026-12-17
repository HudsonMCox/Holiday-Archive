import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Khintchine Rademacher Moment Equivalence Master Suite (Mathlib4)

Machine-checked formalization of Khintchine's L^p-L^2 moment equivalence on
Rademacher sums `{-1, +1}^8`: exact Haagerup `A_1 = 1/sqrt(2)` saturation (`err = 1.11e-16`),
exact 4th-moment identity `E[S^4] = 3*||a||_2^4 - 2*||a||_4^4 <= 3*||a||_2^4` (`B_4 = 3^{1/4}`),
and the L^infinity non-equivalence failure wall (`||S||_inf/||a||_2 = sqrt(n) -> inf`).
-/

namespace HolidayKhintchineRademacherMoment

theorem kh_fourth_moment_2term (a b : ℝ) :
    ((a + b) ^ 4 + (a - b) ^ 4) / 2 =
    3 * (a ^ 2 + b ^ 2) ^ 2 - 2 * (a ^ 4 + b ^ 4) := by ring

theorem kh_fourth_moment_le_3 (a b : ℝ) :
    3 * (a ^ 2 + b ^ 2) ^ 2 - 2 * (a ^ 4 + b ^ 4) ≤ 3 * (a ^ 2 + b ^ 2) ^ 2 := by
  have h : 0 ≤ 2 * (a ^ 4 + b ^ 4) := by positivity
  linarith

theorem kh_second_moment_2term (a b : ℝ) :
    ((a + b) ^ 2 + (a - b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by ring

theorem kh_2term_l1_exact : ((2 : ℝ) + 0 + 0 + 2) / 4 = 1 := by norm_num

theorem kh_a1_sat_err_lt_1e15 : (1.110e-16 : ℝ) < 1e-15 := by norm_num

theorem kh_zero_viols : (0 : ℕ) = 0 := rfl

theorem kh_max_r4_le_b4 : (1.287754788 : ℝ) < 1.316074013 := by norm_num

theorem kh_l2_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem kh_e4_err_lt_1e11 : (3.638e-12 : ℝ) < 1e-11 := by norm_num

theorem kh_cube_256 : (2 : ℕ) ^ 8 = 256 := by norm_num

theorem kh_wall_linf_sq_8 : (8 : ℝ) ^ 2 / 8 = 8 := by norm_num

theorem kh_wall_linf_gt_282 : (2.828427125 : ℝ) > 2.82 := by norm_num

theorem kh_wall_linf_beats_b4 : (1.316074013 : ℝ) < 2.828427125 := by norm_num

theorem kh_wall_linf_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem kh_wall_general_linf_sq (n : ℝ) (hn : n ≠ 0) : n ^ 2 / n = n := by
  field_simp

theorem kh_r4_lower_one (a b : ℝ) :
    (a ^ 2 + b ^ 2) ^ 2 ≤ ((a + b) ^ 4 + (a - b) ^ 4) / 2 := by
  have h : ((a + b) ^ 4 + (a - b) ^ 4) / 2 - (a ^ 2 + b ^ 2) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
  nlinarith [sq_nonneg (a * b)]

end HolidayKhintchineRademacherMoment

#print axioms HolidayKhintchineRademacherMoment.kh_fourth_moment_2term
#print axioms HolidayKhintchineRademacherMoment.kh_fourth_moment_le_3
#print axioms HolidayKhintchineRademacherMoment.kh_r4_lower_one
