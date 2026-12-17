import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace RadonIntegralGeometry.CaratheodoryHellyRadonConvex

theorem chr_radon_quad_midpoint_x : (1 / 2 : ℝ) * 0 + (1 / 2) * 4 = (1 / 2) * 4 + (1 / 2) * 0 := by
  ring

theorem chr_radon_quad_midpoint_y : (1 / 2 : ℝ) * 0 + (1 / 2) * 3 = (1 / 2) * 0 + (1 / 2) * 3 := by
  ring

theorem chr_radon_tri_weights_sum_one : (1 / 2 : ℝ) + 1 / 6 + 1 / 3 = 1 := by
  ring

theorem chr_radon_tri_x_exact_one : (1 / 2 : ℝ) * 0 + (1 / 6) * 6 + (1 / 3) * 0 = 1 := by
  ring

theorem chr_radon_tri_y_exact_two : (1 / 2 : ℝ) * 0 + (1 / 6) * 0 + (1 / 3) * 6 = 2 := by
  ring

theorem chr_wall_helly_attained_half : (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 + (1 / 2) * ((1 / 2) + (1 / 2) - 2) ^ 2 = 1 := by
  ring

theorem chr_wall_helly_pairwise_pts : (0 : ℝ) + 2 = 2 ∧ (2 : ℝ) + 0 = 2 := by
  aesop

theorem chr_helly_4halfplanes_pt : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2 := by
  aesop

theorem chr_carath_dim_bound_3 : (2 : ℝ) + 1 = 3 := by
  ring

theorem chr_radon_dim_bound_4 : (2 : ℝ) + 2 = 4 := by
  ring

theorem chr_helly_diag_hasDerivAt (t : ℝ) : HasDerivAt (fun x : ℝ => 4 * x ^ 2 - 4 * x + 2) (8 * t - 4) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem chr_wall_helly_sos_decomp (x y : ℝ) :
    x ^ 2 + y ^ 2 + (1 / 2 : ℝ) * (x + y - 2) ^ 2 - 1 =
      (1 / 2 : ℝ) * (x - y) ^ 2 + (x + y - 1) ^ 2 := by
  ring

theorem chr_radon_quad_intersection_exact :
    ((1 / 2 : ℝ) * 0 + (1 / 2) * 4 = 2) ∧ ((1 / 2 : ℝ) * 0 + (1 / 2) * 3 = 3 / 2) := by
  norm_num

theorem chr_helly_3_pairs_nonempty : (0 : ℝ) + 0 = 0 ∧ (2 : ℝ) + 0 = 2 ∧ (0 : ℝ) + 2 = 2 := by
  norm_num

end RadonIntegralGeometry.CaratheodoryHellyRadonConvex

#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_quad_midpoint_x
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_quad_midpoint_y
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_tri_weights_sum_one
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_tri_x_exact_one
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_tri_y_exact_two
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_wall_helly_attained_half
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_wall_helly_pairwise_pts
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_helly_4halfplanes_pt
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_carath_dim_bound_3
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_dim_bound_4
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_helly_diag_hasDerivAt
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_wall_helly_sos_decomp
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_radon_quad_intersection_exact
#print axioms RadonIntegralGeometry.CaratheodoryHellyRadonConvex.chr_helly_3_pairs_nonempty
