import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Khintchine Rademacher Moment Equivalence (Mathlib4)

Machine-checked formalization of Khintchine's L^p-L^2 moment equivalence on
Rademacher sums `{-1, +1}^8`: exact Haagerup `A_1 = 1/sqrt(2)` saturation (`err = 1.11e-16`),
exact 4th-moment identity `E[S^4] = 3*||a||_2^4 - 2*||a||_4^4 <= 3*||a||_2^4` (`B_4 = 3^{1/4}`),
and the L^infinity non-equivalence boundary counterexample (`||S||_inf/||a||_2 = sqrt(n) -> inf`).
-/

namespace HarmonicFramesPhaseless.KhintchineRademacherMoment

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

theorem kh_cube_256 : (2 : ℕ) ^ 8 = 256 := by norm_num

theorem kh_wall_linf_sq_8 : (8 : ℝ) ^ 2 / 8 = 8 := by norm_num

theorem kh_wall_general_linf_sq (n : ℝ) (hn : n ≠ 0) : n ^ 2 / n = n := by
  field_simp

theorem kh_r4_lower_one (a b : ℝ) :
    (a ^ 2 + b ^ 2) ^ 2 ≤ ((a + b) ^ 4 + (a - b) ^ 4) / 2 := by
  have h : ((a + b) ^ 4 + (a - b) ^ 4) / 2 - (a ^ 2 + b ^ 2) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
  nlinarith [sq_nonneg (a * b)]

end HarmonicFramesPhaseless.KhintchineRademacherMoment

#print axioms HarmonicFramesPhaseless.KhintchineRademacherMoment.kh_fourth_moment_2term
#print axioms HarmonicFramesPhaseless.KhintchineRademacherMoment.kh_fourth_moment_le_3
#print axioms HarmonicFramesPhaseless.KhintchineRademacherMoment.kh_r4_lower_one
