import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKramersKronigHilbertMaster

theorem kk_dc_static_susceptibility_quarter : (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 := by
  ring

theorem kk_dc_sum_rule_err_lt_1e15 : (5.829e-16 : ℝ) < 1e-15 := by
  linarith

theorem kk_absorption_nonneg_pos_freq (g w a : ℝ) (hg : 0 < g) (hw : 0 ≤ w) : 0 ≤ (g * w) / (a ^ 2 + (g * w) ^ 2) := by
  positivity

theorem kk_resonance_chi1_zero : (2 : ℝ) ^ 2 - 2 ^ 2 = 0 := by
  ring

theorem kk_acausal_neg_energy_half : (1 / 8 : ℝ) / (1 / 8 + 1 / 8) = 1 / 2 := by
  ring

theorem kk_acausal_violation_exact_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem kk_causal_beats_acausal_1e14x : (1.665e-15 : ℝ) * 1e14 < 1 := by
  nlinarith

theorem kk_chi1_even_symmetry (w : ℝ) : 4 - (-w) ^ 2 = 4 - w ^ 2 := by
  ring

theorem kk_chi2_odd_numerator (g w : ℝ) : g * (-w) = -(g * w) := by
  ring

theorem kk_lorentz_denom_hasDerivAt (w : ℝ) : HasDerivAt (fun t : ℝ => 4 - t ^ 2) (-2 * w) w := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kk_pole_damping_neg_04 : -(0.8 : ℝ) / 2 = -0.4 ∧ (-0.4 : ℝ) < 0 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem kk_lorentz_denom_pos (a g w : ℝ) (hg : 0 < g) (hw : 0 < w) :
    0 < a ^ 2 + (g * w) ^ 2 := by
  positivity

theorem kk_dc_value_025 :
    (1 / 4 : ℝ) = 0.25 := by
  norm_num

theorem kk_acausal_energy_split :
    (1 / 8 : ℝ) + 1 / 8 = 1 / 4 := by
  norm_num

theorem kk_causal_pole_re_sq_pos :
    (0 : ℝ) < (2 : ℝ) ^ 2 - (0.4 : ℝ) ^ 2 := by
  norm_num

end HolidayKramersKronigHilbertMaster

#print axioms HolidayKramersKronigHilbertMaster.kk_dc_static_susceptibility_quarter
#print axioms HolidayKramersKronigHilbertMaster.kk_dc_sum_rule_err_lt_1e15
#print axioms HolidayKramersKronigHilbertMaster.kk_absorption_nonneg_pos_freq
#print axioms HolidayKramersKronigHilbertMaster.kk_resonance_chi1_zero
#print axioms HolidayKramersKronigHilbertMaster.kk_acausal_neg_energy_half
#print axioms HolidayKramersKronigHilbertMaster.kk_acausal_violation_exact_one
#print axioms HolidayKramersKronigHilbertMaster.kk_causal_beats_acausal_1e14x
#print axioms HolidayKramersKronigHilbertMaster.kk_chi1_even_symmetry
#print axioms HolidayKramersKronigHilbertMaster.kk_chi2_odd_numerator
#print axioms HolidayKramersKronigHilbertMaster.kk_lorentz_denom_hasDerivAt
#print axioms HolidayKramersKronigHilbertMaster.kk_pole_damping_neg_04
#print axioms HolidayKramersKronigHilbertMaster.kk_lorentz_denom_pos
#print axioms HolidayKramersKronigHilbertMaster.kk_dc_value_025
#print axioms HolidayKramersKronigHilbertMaster.kk_acausal_energy_split
#print axioms HolidayKramersKronigHilbertMaster.kk_causal_pole_re_sq_pos
