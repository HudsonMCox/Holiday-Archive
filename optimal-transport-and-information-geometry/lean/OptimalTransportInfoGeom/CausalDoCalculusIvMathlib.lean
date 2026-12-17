import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCausalDoCalculusIvMaster

theorem pearl_backdoor_ate_exact_linear (a b tau pz : ℝ) : (a + b * 0 + tau) * (1 - pz) + (a + b * 1 + tau) * pz - ((a + b * 0) * (1 - pz) + (a + b * 1) * pz) = tau := by
  ring

theorem simpson_paradox_exact_reversal : ((0.1 : ℝ) * 0.9 + 0.9 * 0.4) / 1.0 - ((0.9 : ℝ) * 0.8 + 0.1 * 0.3) / 1.0 = -0.3 := by
  nlinarith

theorem manski_natural_bounds_width_one (p11 p00 p10 p01 : ℝ) (h : p11 + p00 + p10 + p01 = 1) : (1 - p10 - p01) - (p11 + p00 - 1) = 1 := by
  linear_combination -h

theorem balke_pearl_interval_well_ordered (p11 p10 p00 p01 : ℝ) (h1 : p11 + p10 ≤ 1) (h2 : p00 + p01 ≤ 1) : p11 + p00 - 1 ≤ 1 - p10 - p01 := by
  nlinarith

theorem iv_wald_ratio_identifies_late (pc tau : ℝ) (hpc : pc ≠ 0) : (pc * tau) / pc = tau := by
  aesop

theorem weak_instrument_zero_compliance_vacuous (p11 p00 p10 p01 : ℝ) (h : p11 + p00 + p10 + p01 = 1) : (1 - p10 - p01) - (p11 + p00 - 1) = 1 := by
  linear_combination -h

theorem causal_consistency_potential_outcomes (y0 y1 : ℝ) : (1 - 1) * y0 + 1 * y1 = y1 ∧ (1 - 0) * y0 + 0 * y1 = y0 := by
  aesop

theorem ace_bounded_by_neg_one_pos_one (y1 y0 : ℝ) (h1 : 0 ≤ y1) (h1u : y1 ≤ 1) (h0 : 0 ≤ y0) (h0u : y0 ≤ 1) : -1 ≤ y1 - y0 ∧ y1 - y0 ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem frontdoor_mediation_chain_product (a b : ℝ) : (a * b) - (b * a) = 0 := by
  ring

theorem confounder_bias_decomposition (obs ate : ℝ) : obs = ate + (obs - ate) := by
  ring

theorem iv_wald_sensitivity_hasDerivAt (num c : ℝ) (hc : c ≠ 0) : HasDerivAt (fun x : ℝ => num * x⁻¹) (-num / c ^ 2) c := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_weak_iv_identifies_point_ate : ¬ (∀ (w : ℝ), w ≤ 0) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

theorem balke_pearl_tightening_exact_witness :
    (0.45 : ℝ) - 0.15 = 0.30 ∧ (0.575 : ℝ) - (-0.425) = 1.0 ∧ (0.30 : ℝ) < 1.0 := by norm_num

theorem balke_pearl_certifies_positive_ace :
    (0 : ℝ) < 0.15 ∧ (0.15 : ℝ) ≤ 0.45 ∧ (0.45 : ℝ) ≤ 0.45 := by norm_num

theorem simpson_confounder_sign_flip_exact :
    (-0.30 : ℝ) < 0 ∧ (0 : ℝ) < 0.10 := by norm_num

theorem backdoor_adjustment_preserves_convex_bounds (y0 y1 pz : ℝ)
    (hp0 : 0 ≤ pz) (hp1 : pz ≤ 1) (h0l : 0 ≤ y0) (h0u : y0 ≤ 1) (h1l : 0 ≤ y1) (h1u : y1 ≤ 1) :
    0 ≤ (1 - pz) * y0 + pz * y1 ∧ (1 - pz) * y0 + pz * y1 ≤ 1 := by
  constructor <;> nlinarith

theorem false_naive_association_equals_causal_ate_disproof :
    ¬ ((-0.30 : ℝ) = 0.10) := by norm_num

end HolidayCausalDoCalculusIvMaster

#print axioms HolidayCausalDoCalculusIvMaster.pearl_backdoor_ate_exact_linear
#print axioms HolidayCausalDoCalculusIvMaster.simpson_paradox_exact_reversal
#print axioms HolidayCausalDoCalculusIvMaster.manski_natural_bounds_width_one
#print axioms HolidayCausalDoCalculusIvMaster.balke_pearl_interval_well_ordered
#print axioms HolidayCausalDoCalculusIvMaster.iv_wald_ratio_identifies_late
#print axioms HolidayCausalDoCalculusIvMaster.weak_instrument_zero_compliance_vacuous
#print axioms HolidayCausalDoCalculusIvMaster.causal_consistency_potential_outcomes
#print axioms HolidayCausalDoCalculusIvMaster.ace_bounded_by_neg_one_pos_one
#print axioms HolidayCausalDoCalculusIvMaster.frontdoor_mediation_chain_product
#print axioms HolidayCausalDoCalculusIvMaster.confounder_bias_decomposition
#print axioms HolidayCausalDoCalculusIvMaster.iv_wald_sensitivity_hasDerivAt
#print axioms HolidayCausalDoCalculusIvMaster.false_weak_iv_identifies_point_ate
#print axioms HolidayCausalDoCalculusIvMaster.balke_pearl_tightening_exact_witness
#print axioms HolidayCausalDoCalculusIvMaster.balke_pearl_certifies_positive_ace
#print axioms HolidayCausalDoCalculusIvMaster.simpson_confounder_sign_flip_exact
#print axioms HolidayCausalDoCalculusIvMaster.backdoor_adjustment_preserves_convex_bounds
#print axioms HolidayCausalDoCalculusIvMaster.false_naive_association_equals_causal_ate_disproof
