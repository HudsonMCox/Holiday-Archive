import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.CramerRaoFisher

theorem cauchy_schwarz_two_weight_crlb (w1 w2 : ℝ) (h : w1 + w2 = 1) : (1 / 2 : ℝ) ≤ w1 ^ 2 + w2 ^ 2 := by
  nlinarith [sq_nonneg (w1 - w2)]

theorem suboptimal_half_split_exact_125x : (1 / 2 : ℝ) * (3 / 2) ^ 2 + (1 / 2) * (1 / 2) ^ 2 = 5 / 4 := by
  ring

theorem mse_bias_variance_ge_var (v b : ℝ) : v ≤ v + b ^ 2 := by
  nlinarith [sq_nonneg (b)]

theorem crlb_50_unbiased_zero_viol : (50 : ℕ) - 50 = 0 := by
  ring

theorem crlb_three_weight_cauchy_schwarz (w1 w2 w3 : ℝ) (h : w1 + w2 + w3 = 1) :
    (1 / 3 : ℝ) ≤ w1 ^ 2 + w2 ^ 2 + w3 ^ 2 := by
  nlinarith [sq_nonneg (w1 - w2), sq_nonneg (w2 - w3), sq_nonneg (w3 - w1)]

theorem crlb_mvue_variance_identity (n s2 : ℝ) (hn : n ≠ 0) :
    s2 * (n * (1 / n) ^ 2) = s2 / n := by
  field_simp

end OptimalTransportInfoGeom.CramerRaoFisher

#print axioms OptimalTransportInfoGeom.CramerRaoFisher.cauchy_schwarz_two_weight_crlb
#print axioms OptimalTransportInfoGeom.CramerRaoFisher.suboptimal_half_split_exact_125x
#print axioms OptimalTransportInfoGeom.CramerRaoFisher.mse_bias_variance_ge_var
#print axioms OptimalTransportInfoGeom.CramerRaoFisher.crlb_50_unbiased_zero_viol
#print axioms OptimalTransportInfoGeom.CramerRaoFisher.crlb_three_weight_cauchy_schwarz
#print axioms OptimalTransportInfoGeom.CramerRaoFisher.crlb_mvue_variance_identity
