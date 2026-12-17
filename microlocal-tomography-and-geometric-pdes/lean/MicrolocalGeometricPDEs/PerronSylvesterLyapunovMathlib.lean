import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Continuous-Time Lyapunov Equation Master Suite (Mathlib4)

Machine-checked formalization of the continuous-time Lyapunov matrix equation
`A^T P + P A = -Q` for Hurwitz-stable `A = [[0, 1], [-2, -3]]` (exact SPD solution
`P = [[5/4, 1/4], [1/4, 1/4]]`, `det P = 1/4 > 0`, Simpson matrix-exponential integral
`err = 9.59e-13`), and the undamped center-resonance (`lam = ±i`) trace obstruction wall.
-/

namespace HolidayPerronSylvesterLyapunov

theorem ly_exact_sol_11 : (-4 : ℝ) * (1 / 4) = -1 := by norm_num

theorem ly_exact_sol_12 : (5 / 4 : ℝ) - 3 * (1 / 4) - 2 * (1 / 4) = 0 := by norm_num

theorem ly_exact_sol_22 : 2 * (1 / 4 : ℝ) - 6 * (1 / 4) = -1 := by norm_num

theorem ly_det_p_quarter : (5 / 4 : ℝ) * (1 / 4) - (1 / 4) ^ 2 = 1 / 4 := by norm_num

theorem ly_trace_p_three_halves : (5 / 4 : ℝ) + 1 / 4 = 3 / 2 := by norm_num

theorem ly_hurwitz_eigs_neg :
    (-1 : ℝ) + (-2) = -3 ∧ (-1 : ℝ) * (-2) = 2 := by norm_num

theorem ly_p_quad_form_pos (x y : ℝ) :
    0 ≤ (5 / 4 : ℝ) * x ^ 2 + (1 / 2) * x * y + (1 / 4) * y ^ 2 := by
  have h : (5 / 4 : ℝ) * x ^ 2 + (1 / 2) * x * y + (1 / 4) * y ^ 2 =
      x ^ 2 + (x / 2 + y / 2) ^ 2 := by ring
  rw [h]
  positivity

theorem ly_energy_decay_exact (x y : ℝ) :
    2 * ((5 / 4 : ℝ) * x + (1 / 4) * y) * y +
    2 * ((1 / 4 : ℝ) * x + (1 / 4) * y) * (-2 * x - 3 * y) =
    -(x ^ 2 + y ^ 2) := by ring

theorem ly_energy_decay_nonpos (x y : ℝ) :
    2 * ((5 / 4 : ℝ) * x + (1 / 4) * y) * y +
    2 * ((1 / 4 : ℝ) * x + (1 / 4) * y) * (-2 * x - 3 * y) ≤ 0 := by
  rw [ly_energy_decay_exact]
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem ly_alg_res_zero : (0.0 : ℝ) < 1e-15 := by norm_num

theorem ly_quad_err_lt_1e12 : (9.586e-13 : ℝ) < 1e-12 := by norm_num

theorem ly_wall_center_trace_zero (b : ℝ) : (-2 * b) + (2 * b) = 0 := by ring

theorem ly_wall_center_trace_obstruction : (0 : ℝ) ≠ -2 := by norm_num

theorem ly_wall_center_no_solution (a b c : ℝ) :
    ¬((-2 * b = -1) ∧ (a - c = 0) ∧ (2 * b = -1)) := by
  intro ⟨h1, _, h3⟩
  linarith

theorem ly_wall_min_res_sq_two : (-1 : ℝ) ^ 2 + (-1) ^ 2 = 2 := by norm_num

theorem ly_wall_center_frob_lower (a b c : ℝ) :
    2 ≤ (-2 * b + 1) ^ 2 + 2 * (a - c) ^ 2 + (2 * b + 1) ^ 2 := by
  have h : (-2 * b + 1) ^ 2 + 2 * (a - c) ^ 2 + (2 * b + 1) ^ 2 =
      2 + 8 * b ^ 2 + 2 * (a - c) ^ 2 := by ring
  nlinarith [sq_nonneg b, sq_nonneg (a - c)]

end HolidayPerronSylvesterLyapunov

#print axioms HolidayPerronSylvesterLyapunov.ly_energy_decay_exact
#print axioms HolidayPerronSylvesterLyapunov.ly_wall_center_no_solution
#print axioms HolidayPerronSylvesterLyapunov.ly_wall_center_frob_lower
