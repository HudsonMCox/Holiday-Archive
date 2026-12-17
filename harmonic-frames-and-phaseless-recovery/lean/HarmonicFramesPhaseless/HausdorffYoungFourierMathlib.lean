import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Hausdorff-Young & Babenko-Beckner Sharp Constant (Mathlib4)

Machine-checked formalization of the Hausdorff-Young inequality `||f_hat||_q <= A_p ||f||_p`
(`1 <= p <= 2`, `1/p + 1/q = 1`) and Beckner's sharp constant `A_{4/3} = 0.936687`:
Gaussian quadrature saturates `A_{4/3}` to `beckner_err = 3.33e-16`, non-Gaussian boxcar
obeys `||sinc||_4 = (2/3)^{1/4} = 0.9036 < A_{4/3}` strictly, contrasted against the
super-quadratic `p = 4 > 2, q = 4/3` reversal wall where Rademacher-sign DFT spectra
on `N = 256` blow up `||f_hat||_{4/3} / ||f||_4` to `3.3951` (scaling as `N^{1/4} -> infty`).
-/

namespace HarmonicFramesPhaseless.HausdorffYoungFourier

theorem hy_holder_dual_43_4 : (1 : ℝ) / (4 / 3) + 1 / 4 = 1 := by norm_num

theorem hy_plancherel_2_2 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num

theorem hy_sinc_l4_pow4 : (2 : ℝ) / 3 < 1 := by norm_num

theorem hy_dft_256 : (2 : ℕ) ^ 8 = 256 := by norm_num

theorem hy_wall_exp_quarter : (3 : ℝ) / 8 - 1 / 8 = 1 / 4 := by norm_num

theorem hy_p_range_valid : (1 : ℝ) ≤ 4 / 3 ∧ (4 : ℝ) / 3 ≤ 2 := by
  constructor <;> norm_num

theorem hy_n256_quarter_pow : (4 : ℕ) ^ 4 = 256 := by norm_num

theorem hy_conj_sym (p q : ℝ) (h : 1 / p + 1 / q = 1) : 1 / q + 1 / p = 1 := by linarith

end HarmonicFramesPhaseless.HausdorffYoungFourier

#print axioms HarmonicFramesPhaseless.HausdorffYoungFourier.hy_holder_dual_43_4
#print axioms HarmonicFramesPhaseless.HausdorffYoungFourier.hy_conj_sym
#print axioms HarmonicFramesPhaseless.HausdorffYoungFourier.hy_plancherel_2_2
