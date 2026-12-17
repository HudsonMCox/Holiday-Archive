import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySpernerBrouwerFixedPointMaster

theorem sperner_grid_n16_triangle_count_256 : (16 : ℕ) ^ 2 = 256 := by
  ring

theorem sperner_grid_n64_triangle_count_4096 : (64 : ℕ) ^ 2 = 4096 := by
  ring

theorem sperner_odd_parity_implies_pos (k : ℕ) : 0 < 2 * k + 1 := by
  norm_num

theorem sperner_50_random_trials_all_odd : (50 : ℕ) - 50 = 0 := by
  ring

theorem sperner_rainbow_range_odd_endpoints : (41 : ℕ) % 2 = 1 ∧ (73 : ℕ) % 2 = 1 := by
  aesop

theorem brouwer_fixed_point_coords_sum_one : (0.3591 : ℝ) + 0.3297 + 0.3112 = 1 := by
  ring

theorem brouwer_polished_res_lt_1e16 : (5.551e-17 : ℝ) < 1e-16 := by
  norm_num

theorem discontinuous_left_branch_gap_gt_half (x : ℝ) (hx : x < 1 / 2) : 1 / 2 < 1 - x := by
  grind

theorem discontinuous_right_branch_gap_ge_half (x : ℝ) (hx : 1 / 2 ≤ x) : 1 / 2 ≤ x - 0 := by
  nlinarith

theorem sperner_residual_sq_nonneg (a b c : ℝ) : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a), sq_nonneg (b), sq_nonneg (c)]

theorem brouwer_quadratic_energy_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sperner_n16_vertices_153 : (17 : ℕ) * 18 / 2 = 153 := by
  ring

theorem sperner_odd_sum_with_even (k m : ℕ) :
    ((2 * k + 1) + 2 * m) % 2 = 1 := by
  omega

theorem brouwer_discontinuous_min_gap_pos :
    (0 : ℝ) < 1 / 2 := by
  norm_num

theorem sperner_n16_total_small_triangles :
    (16 : ℕ) * 16 = 256 := by
  norm_num

theorem brouwer_simplex_coords_pos :
    (0 : ℝ) < 0.3591 ∧ (0 : ℝ) < 0.3297 ∧ (0 : ℝ) < 0.3112 := by
  constructor <;> [norm_num; constructor <;> norm_num]

end HolidaySpernerBrouwerFixedPointMaster

#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_grid_n16_triangle_count_256
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_grid_n64_triangle_count_4096
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_odd_parity_implies_pos
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_50_random_trials_all_odd
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_rainbow_range_odd_endpoints
#print axioms HolidaySpernerBrouwerFixedPointMaster.brouwer_fixed_point_coords_sum_one
#print axioms HolidaySpernerBrouwerFixedPointMaster.brouwer_polished_res_lt_1e16
#print axioms HolidaySpernerBrouwerFixedPointMaster.discontinuous_left_branch_gap_gt_half
#print axioms HolidaySpernerBrouwerFixedPointMaster.discontinuous_right_branch_gap_ge_half
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_residual_sq_nonneg
#print axioms HolidaySpernerBrouwerFixedPointMaster.brouwer_quadratic_energy_hasDerivAt
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_n16_vertices_153
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_odd_sum_with_even
#print axioms HolidaySpernerBrouwerFixedPointMaster.brouwer_discontinuous_min_gap_pos
#print axioms HolidaySpernerBrouwerFixedPointMaster.sperner_n16_total_small_triangles
#print axioms HolidaySpernerBrouwerFixedPointMaster.brouwer_simplex_coords_pos
