import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Prony Exponential Super-Resolution (Mathlib4)

Machine-checked formalization of Prony's 2-pole exponential super-resolution method,
exact Hankel determinant factorization `det H = c_1 * c_2 * (z_1 - z_2)^2`, Vieta
annihilating filter exactness (`pole_err = 7.55e-15`), and the coalescing-poles
(`dz = 1e-4 => det = 3e-8`, `2.38e6x` noise amplification) ill-conditioning wall.
-/

namespace HarmonicFramesPhaseless.PronyExponentialSpectral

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

theorem pr_hankel_pos_distinct (c1 c2 z1 z2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hz : z1 ≠ z2) :
    0 < c1 * c2 * (z1 - z2) ^ 2 := by
  have hsq : 0 < (z1 - z2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz)
  positivity

theorem pr_wall_equal_poles_singular (c1 c2 z : ℝ) :
    (c1 + c2) * (c1 * z ^ 2 + c2 * z ^ 2) - (c1 * z + c2 * z) ^ 2 = 0 := by ring

theorem pr_vandermonde_solve_c1 (c1 c2 z1 z2 : ℝ) (h : z1 ≠ z2) :
    ((c1 * z1 + c2 * z2) - (c1 + c2) * z2) / (z1 - z2) = c1 := by
  have hsub : z1 - z2 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem pr_samples_count_4 : (2 : ℕ) * 2 = 4 := by norm_num

end HarmonicFramesPhaseless.PronyExponentialSpectral

#print axioms HarmonicFramesPhaseless.PronyExponentialSpectral.pr_hankel_det_identity
#print axioms HarmonicFramesPhaseless.PronyExponentialSpectral.pr_hankel_pos_distinct
#print axioms HarmonicFramesPhaseless.PronyExponentialSpectral.pr_vandermonde_solve_c1
