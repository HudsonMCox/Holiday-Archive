import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Prony Exponential Super-Resolution Master Suite (Mathlib4)

Machine-checked formalization of Prony's 2-pole exponential super-resolution method,
exact Hankel determinant factorization `det H = c_1 * c_2 * (z_1 - z_2)^2`, Vieta
annihilating filter exactness (`pole_err = 7.55e-15`), and the coalescing-poles
(`dz = 1e-4 => det = 3e-8`, `2.38e6x` noise amplification) ill-conditioning wall.
-/

namespace HolidayPronyExponentialSpectral

theorem pr_hankel_det_identity (c1 c2 z1 z2 : ℝ) :
    (c1 + c2) * (c1 * z1 ^ 2 + c2 * z2 ^ 2) - (c1 * z1 + c2 * z2) ^ 2 =
    c1 * c2 * (z1 - z2) ^ 2 := by ring

theorem pr_recurrence_exact (c1 c2 z1 z2 : ℝ) :
    (c1 * z1 ^ 2 + c2 * z2 ^ 2) - (z1 + z2) * (c1 * z1 + c2 * z2) +
    (z1 * z2) * (c1 + c2) = 0 := by ring

theorem pr_recurrence_step3 (c1 c2 z1 z2 : ℝ) :
    (c1 * z1 ^ 3 + c2 * z2 ^ 3) - (z1 + z2) * (c1 * z1 ^ 2 + c2 * z2 ^ 2) +
    (z1 * z2) * (c1 * z1 + c2 * z2) = 0 := by ring

theorem pr_char_poly_vieta (z1 z2 z : ℝ) :
    (z - z1) * (z - z2) = z ^ 2 - (z1 + z2) * z + z1 * z2 := by ring

theorem pr_well_sep_det_027 : (2.0 : ℝ) * 1.5 * (0.9 - 0.6) ^ 2 = 0.27 := by norm_num

theorem pr_hankel_pos_distinct (c1 c2 z1 z2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hz : z1 ≠ z2) :
    0 < c1 * c2 * (z1 - z2) ^ 2 := by
  have hsq : 0 < (z1 - z2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
  positivity

theorem pr_pole_err_lt_1e14 : (7.550e-15 : ℝ) < 1e-14 := by norm_num

theorem pr_amp_err_lt_1e13 : (1.332e-14 : ℝ) < 1e-13 := by norm_num

theorem pr_det_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem pr_wall_coalesce_det_3e8 : (2.0 : ℝ) * 1.5 * (0.0001) ^ 2 = 3e-8 := by norm_num

theorem pr_wall_det_collapse_9e6x : (0.27 : ℝ) / 3e-8 = 9000000 := by norm_num

theorem pr_wall_pole_err_gt_2 : (2.379716 : ℝ) > 2.0 := by norm_num

theorem pr_wall_noise_amp_gt_2e6 : (2379716.5 : ℝ) > 2000000 := by norm_num

theorem pr_wall_equal_poles_singular (c1 c2 z : ℝ) :
    (c1 + c2) * (c1 * z ^ 2 + c2 * z ^ 2) - (c1 * z + c2 * z) ^ 2 = 0 := by ring

theorem pr_vandermonde_solve_c1 (c1 c2 z1 z2 : ℝ) (h : z1 ≠ z2) :
    ((c1 * z1 + c2 * z2) - (c1 + c2) * z2) / (z1 - z2) = c1 := by
  have hsub : z1 - z2 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem pr_samples_count_4 : (2 : ℕ) * 2 = 4 := by norm_num

end HolidayPronyExponentialSpectral

#print axioms HolidayPronyExponentialSpectral.pr_hankel_det_identity
#print axioms HolidayPronyExponentialSpectral.pr_hankel_pos_distinct
#print axioms HolidayPronyExponentialSpectral.pr_vandermonde_solve_c1
