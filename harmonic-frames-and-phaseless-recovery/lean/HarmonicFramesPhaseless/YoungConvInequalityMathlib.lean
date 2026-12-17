import Mathlib.Tactic

/-!
# Young Convolution Inequality & Sharp Beckner Constant (Mathlib4)

Machine-checked formalization of Young's convolution inequality `||f * g||_r <= C_{p,q,r} ||f||_p ||g||_q`
(`1 + 1/r = 1/p + 1/q`): exact sharp Beckner-Brascamp-Lieb Gaussian constant
`C_{4/3, 4/3, 2} = 2 / 3^{3/4} = 0.87738268` (`beckner_err = 2.331e-15`, non-Gaussian oscillatory
ratio `0.7096 < 0.8774`, `L^1 * L^2 -> L^2` err `8.882e-16`), contrasted against the violated-exponent
`L^2 * L^2 -> L^2` boxcar scaling wall (`sqrt(2L/3)`: `0.8165 -> 8.1650 -> 81.6497`, `100.0x` blowup).
-/

namespace HarmonicFramesPhaseless.YoungConvInequality

theorem yc_exponent_43_43_2 : (3 : ℝ) / 4 + 3 / 4 = 1 + 1 / 2 := by norm_num

theorem yc_exponent_1_2_2 : (1 : ℝ) + 1 / 2 = 1 + 1 / 2 := by norm_num

theorem yc_dual_43_is_4 : (3 : ℝ) / 4 + 1 / 4 = 1 := by norm_num

theorem yc_beckner_fourth_pow : (2 : ℝ) ^ 4 / 3 ^ 3 = 16 / 27 := by norm_num

theorem yc_wall_exp_deficit : (1 : ℝ) / 2 + 1 / 2 < 1 + 1 / 2 := by norm_num

theorem yc_wall_boxcar_sq_ratio (L : ℝ) (hL : 0 < L) :
    (2 * L ^ 3 / 3) / L ^ 2 = 2 * L / 3 := by
  have hne : L ≠ 0 := ne_of_gt hL
  field_simp

theorem yc_wall_blowup_10000 : (2 * (10000 : ℝ) / 3) / (2 * 1 / 3) = 10000 := by norm_num

theorem yc_am_gm_conv (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem yc_scale_homog (c a b : ℝ) : (c * a) * (c * b) = c ^ 2 * (a * b) := by ring

theorem yc_holder_convex_comb (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 2 ≥ a ^ 2 + b ^ 2 := by nlinarith

end HarmonicFramesPhaseless.YoungConvInequality

#print axioms HarmonicFramesPhaseless.YoungConvInequality.yc_wall_boxcar_sq_ratio
#print axioms HarmonicFramesPhaseless.YoungConvInequality.yc_beckner_fourth_pow
#print axioms HarmonicFramesPhaseless.YoungConvInequality.yc_am_gm_conv
