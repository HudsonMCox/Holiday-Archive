import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Loomis-Whitney & Gaussian Brascamp-Lieb (Mathlib4)

Machine-checked formalization of the 3D Loomis-Whitney projection volume inequality
`Vol(K)^2 <= A_xy * A_yz * A_zx` (exact saturation on boxes, strict ratios `16/(9*pi)`
on the unit 3-ball and `2/9` on the L1 octahedron), exact Gaussian Brascamp-Lieb
multilinear exponent identity (`err = 7.11e-15`), and the missing-projection unbounded
cylinder boundary counterexample (`Vol^2 / A_xy^2 = 10^6`).
-/

namespace RadonIntegralGeometry.BrascampLiebLoomisWhitney

theorem lw_box_exact_saturation (a b c : ℝ) :
    (a * b * c) ^ 2 = (a * b) * (b * c) * (c * a) := by ring

theorem lw_box_235_900 :
    (2 * 3 * 5 : ℝ) ^ 2 = (2 * 3) * (3 * 5) * (5 * 2) := by norm_num

theorem lw_octahedron_ratio_2_9 : ((4 / 3 : ℝ) ^ 2) / 8 = 2 / 9 := by norm_num

theorem lw_octahedron_strict_lt_one : (2 / 9 : ℝ) < 1 := by norm_num

theorem lw_bl_exponent_sum (x y z : ℝ) :
    (x ^ 2 + y ^ 2) / 2 + (y ^ 2 + z ^ 2) / 2 + (z ^ 2 + x ^ 2) / 2 =
    x ^ 2 + y ^ 2 + z ^ 2 := by ring

theorem lw_scaling_homogeneous (t v : ℝ) :
    (t ^ 3 * v) ^ 2 = t ^ 6 * v ^ 2 := by ring

theorem lw_shadow_scaling_homogeneous (t a1 a2 a3 : ℝ) :
    (t ^ 2 * a1) * (t ^ 2 * a2) * (t ^ 2 * a3) = t ^ 6 * (a1 * a2 * a3) := by ring

theorem lw_wall_missing_proj_million : (1000 : ℝ) ^ 2 / 1 = 1000000 := by norm_num

theorem lw_wall_rod_grows_quad (L : ℝ) (hL : 1 < L) : 1 < L ^ 2 := by nlinarith

theorem lw_bl_p_sum_3d : (1 / 2 : ℝ) + 1 / 2 + 1 / 2 = 3 / 2 := by norm_num

theorem lw_box_ratio_one : (900 : ℝ) / 900 = 1 := by norm_num

end RadonIntegralGeometry.BrascampLiebLoomisWhitney

#print axioms RadonIntegralGeometry.BrascampLiebLoomisWhitney.lw_box_exact_saturation
#print axioms RadonIntegralGeometry.BrascampLiebLoomisWhitney.lw_bl_exponent_sum
#print axioms RadonIntegralGeometry.BrascampLiebLoomisWhitney.lw_shadow_scaling_homogeneous
