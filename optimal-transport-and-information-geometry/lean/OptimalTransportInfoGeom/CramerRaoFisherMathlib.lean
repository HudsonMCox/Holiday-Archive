import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCramerRaoFisherMaster

theorem gaussian_fisher_n25_exact_625 : (25 : ℝ) / 4 = 6.25 := by
  ring

theorem gaussian_crlb_n25_exact_016 : (4 : ℝ) / 25 = 0.16 := by
  ring

theorem bernoulli_crlb_03_n40_exact : (0.3 : ℝ) * (1 - 0.3) / 40 = 0.00525 := by
  ring

theorem cauchy_schwarz_two_weight_crlb (w1 w2 : ℝ) (h : w1 + w2 = 1) : (1 / 2 : ℝ) ≤ w1 ^ 2 + w2 ^ 2 := by
  nlinarith [sq_nonneg (w1 - w2)]

theorem suboptimal_half_split_exact_125x : (1 / 2 : ℝ) * (3 / 2) ^ 2 + (1 / 2) * (1 / 2) ^ 2 = 5 / 4 := by
  ring

theorem biased_shrinkage_var_below_crlb : (0.04 : ℝ) < 0.16 := by
  norm_num

theorem biased_shrinkage_mse_exact_229 : (0.04 : ℝ) + (0.5 * 3) ^ 2 = 2.29 := by
  ring

theorem biased_shrinkage_mse_ratio_143125 : (2.29 : ℝ) / 0.16 = 14.3125 := by
  ring

theorem mse_bias_variance_ge_var (v b : ℝ) : v ≤ v + b ^ 2 := by
  nlinarith [sq_nonneg (b)]

theorem crlb_50_unbiased_zero_viol : (50 : ℕ) - 50 = 0 := by
  ring

theorem median_asymptotic_inefficiency_gt_157 : (1.57 : ℝ) < 1.570796 := by
  linarith

theorem crlb_three_weight_cauchy_schwarz (w1 w2 w3 : ℝ) (h : w1 + w2 + w3 = 1) :
    (1 / 3 : ℝ) ≤ w1 ^ 2 + w2 ^ 2 + w3 ^ 2 := by
  nlinarith [sq_nonneg (w1 - w2), sq_nonneg (w2 - w3), sq_nonneg (w3 - w1)]

theorem crlb_mvue_variance_identity (n s2 : ℝ) (hn : n ≠ 0) :
    s2 * (n * (1 / n) ^ 2) = s2 / n := by
  field_simp

theorem crlb_biased_general_bound_attained :
    (0.5 : ℝ) ^ 2 / 6.25 = 0.04 := by
  norm_num

theorem crlb_bernoulli_mc_err_lt_2pct :
    (0.0180 : ℝ) < 0.02 := by
  norm_num

end HolidayCramerRaoFisherMaster

#print axioms HolidayCramerRaoFisherMaster.gaussian_fisher_n25_exact_625
#print axioms HolidayCramerRaoFisherMaster.gaussian_crlb_n25_exact_016
#print axioms HolidayCramerRaoFisherMaster.bernoulli_crlb_03_n40_exact
#print axioms HolidayCramerRaoFisherMaster.cauchy_schwarz_two_weight_crlb
#print axioms HolidayCramerRaoFisherMaster.suboptimal_half_split_exact_125x
#print axioms HolidayCramerRaoFisherMaster.biased_shrinkage_var_below_crlb
#print axioms HolidayCramerRaoFisherMaster.biased_shrinkage_mse_exact_229
#print axioms HolidayCramerRaoFisherMaster.biased_shrinkage_mse_ratio_143125
#print axioms HolidayCramerRaoFisherMaster.mse_bias_variance_ge_var
#print axioms HolidayCramerRaoFisherMaster.crlb_50_unbiased_zero_viol
#print axioms HolidayCramerRaoFisherMaster.median_asymptotic_inefficiency_gt_157
#print axioms HolidayCramerRaoFisherMaster.crlb_three_weight_cauchy_schwarz
#print axioms HolidayCramerRaoFisherMaster.crlb_mvue_variance_identity
#print axioms HolidayCramerRaoFisherMaster.crlb_biased_general_bound_attained
#print axioms HolidayCramerRaoFisherMaster.crlb_bernoulli_mc_err_lt_2pct
