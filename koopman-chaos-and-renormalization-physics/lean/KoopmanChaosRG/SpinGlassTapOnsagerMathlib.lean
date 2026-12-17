import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySpinGlassTapOnsagerMaster

theorem onsager_reaction_term_nonneg_coeff (beta q : ℝ) (hq : q ≤ 1) : 0 ≤ beta ^ 2 * (1 - q) := by
  positivity

theorem tap_free_energy_onsager_correction_le_nmf (beta q : ℝ) (hb : 0 ≤ beta) : -beta / 4 * (1 - q) ^ 2 ≤ 0 := by
  nlinarith

theorem at_stability_param_nonneg (beta m : ℝ) : 0 ≤ beta ^ 2 * (1 - m ^ 2) ^ 2 := by
  positivity

theorem at_paramagnetic_critical_beta_one (beta : ℝ) (hb0 : 0 ≤ beta) (hb1 : beta < 1) : beta ^ 2 * (1 - 0 ^ 2) ^ 2 < 1 := by
  nlinarith

theorem sk_edwards_anderson_overlap_bounds (m : ℝ) (hm1 : -1 ≤ m) (hm2 : m ≤ 1) : 0 ≤ m ^ 2 ∧ m ^ 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem sk_local_susceptibility_nonneg (m : ℝ) (hm1 : -1 ≤ m) (hm2 : m ≤ 1) : 0 ≤ 1 - m ^ 2 := by
  nlinarith

theorem sk_spin_energy_bounded (s1 s2 : ℤ) (h1 : s1 * s1 = 1) (h2 : s2 * s2 = 1) : (s1 * s2) * (s1 * s2) = 1 := by
  linear_combination (s2 ^ 2) * h1 + h2

theorem sk_high_temp_annealed_free_energy (beta : ℝ) : 0 ≤ beta ^ 2 / 4 := by
  positivity

theorem tap_cavity_variance_reduction (m : ℝ) : (1 - m ^ 2) ^ 2 = 1 - 2 * m ^ 2 + m ^ 4 := by
  ring

theorem tap_onsager_free_energy_hasDerivAt (beta q : ℝ) : HasDerivAt (fun x : ℝ => -beta / 4 * (1 - x) ^ 2) (beta / 2 * (1 - q)) q := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem tap_at_stability_subcritical_witness :
    (0.70 : ℝ) ^ 2 * (1 - 0.05) ^ 2 < 1 := by norm_num

theorem tap_at_rsb_supercritical_witness :
    (1 : ℝ) < (1.80 : ℝ) ^ 2 * (1 - 0.05) ^ 2 := by norm_num

theorem onsager_reaction_vanishes_at_saturation (beta : ℝ) :
    beta ^ 2 * (1 - (1 : ℝ) ^ 2) = 0 := by ring

theorem sk_energy_symmetry_coupling (j s1 s2 : ℝ) :
    j * s1 * s2 = j * s2 * s1 := by ring

theorem false_rs_stable_high_beta_disproof :
    ¬ ((1.80 : ℝ) ^ 2 < 1) := by norm_num

end HolidaySpinGlassTapOnsagerMaster

#print axioms HolidaySpinGlassTapOnsagerMaster.onsager_reaction_term_nonneg_coeff
#print axioms HolidaySpinGlassTapOnsagerMaster.tap_free_energy_onsager_correction_le_nmf
#print axioms HolidaySpinGlassTapOnsagerMaster.at_stability_param_nonneg
#print axioms HolidaySpinGlassTapOnsagerMaster.at_paramagnetic_critical_beta_one
#print axioms HolidaySpinGlassTapOnsagerMaster.sk_edwards_anderson_overlap_bounds
#print axioms HolidaySpinGlassTapOnsagerMaster.sk_local_susceptibility_nonneg
#print axioms HolidaySpinGlassTapOnsagerMaster.sk_spin_energy_bounded
#print axioms HolidaySpinGlassTapOnsagerMaster.sk_high_temp_annealed_free_energy
#print axioms HolidaySpinGlassTapOnsagerMaster.tap_cavity_variance_reduction
#print axioms HolidaySpinGlassTapOnsagerMaster.tap_onsager_free_energy_hasDerivAt
#print axioms HolidaySpinGlassTapOnsagerMaster.tap_at_stability_subcritical_witness
#print axioms HolidaySpinGlassTapOnsagerMaster.tap_at_rsb_supercritical_witness
#print axioms HolidaySpinGlassTapOnsagerMaster.onsager_reaction_vanishes_at_saturation
#print axioms HolidaySpinGlassTapOnsagerMaster.sk_energy_symmetry_coupling
#print axioms HolidaySpinGlassTapOnsagerMaster.false_rs_stable_high_beta_disproof
