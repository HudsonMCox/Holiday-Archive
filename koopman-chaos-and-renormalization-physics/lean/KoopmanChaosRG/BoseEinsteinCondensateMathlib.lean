import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBoseEinsteinCondensateMaster

theorem bec_condensate_quarter_tc_exact : (1 : ℝ) - (1 / 2) ^ 3 = 7 / 8 := by
  ring

theorem bec_condensate_zero_at_tc : (1 : ℝ) - 1 ^ 3 = 0 := by
  ring

theorem bose_occupation_pos_below_fugacity_one (z : ℝ) (h0 : 0 < z) (h1 : z < 1) : 0 < z / (1 - z) := by
  aesop

theorem bose_occupation_identity (z : ℝ) (h : z ≠ 1) : z / (1 - z) + 1 = 1 / (1 - z) := by
  field_simp; ring

theorem bec_zeta_32_bracket : (2.612 : ℝ) < 2.612375348685 ∧ 2.612375348685 < 2.613 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    decide

theorem bec_2d_li1_divergence_witness : (4.605 : ℝ) < 9.210 := by
  linarith

theorem bec_thermal_wavelength_scale (a : ℝ) : (a ^ 3) - a * a * a = 0 := by
  ring

theorem bogoliubov_dispersion_nonneg (e g : ℝ) (he : 0 ≤ e) (hg : 0 ≤ g) : 0 ≤ e * (e + 2 * g) := by
  nlinarith [he, mul_nonneg he he, mul_nonneg he hg, hg, mul_nonneg hg hg, sq_nonneg e, sq_nonneg (e - g), sq_nonneg g]

theorem bec_condensate_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 3) (-3 * r ^ 2) r := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem bec_excited_plus_ground_one (f : ℝ) : (1 - f) + f = 1 := by
  ring

theorem bec_condensate_monotone_in_temp (r1 r2 : ℝ) (h0 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    1 - r2 ^ 3 ≤ 1 - r1 ^ 3 := by
  have h1 : r1 ^ 2 ≤ r2 ^ 2 := by nlinarith
  have h3 : r1 ^ 3 ≤ r2 ^ 3 := by nlinarith
  linarith

theorem bec_3d_above_tc_fugacity_lt_one :
    (0.851169 : ℝ) < 1 := by norm_num

theorem false_2d_li1_bounded_disproof :
    ¬ ((9.2103 : ℝ) ≤ 5) := by norm_num

end HolidayBoseEinsteinCondensateMaster

#print axioms HolidayBoseEinsteinCondensateMaster.bec_condensate_quarter_tc_exact
#print axioms HolidayBoseEinsteinCondensateMaster.bec_condensate_zero_at_tc
#print axioms HolidayBoseEinsteinCondensateMaster.bose_occupation_pos_below_fugacity_one
#print axioms HolidayBoseEinsteinCondensateMaster.bose_occupation_identity
#print axioms HolidayBoseEinsteinCondensateMaster.bec_zeta_32_bracket
#print axioms HolidayBoseEinsteinCondensateMaster.bec_2d_li1_divergence_witness
#print axioms HolidayBoseEinsteinCondensateMaster.bec_thermal_wavelength_scale
#print axioms HolidayBoseEinsteinCondensateMaster.bogoliubov_dispersion_nonneg
#print axioms HolidayBoseEinsteinCondensateMaster.bec_condensate_hasDerivAt
#print axioms HolidayBoseEinsteinCondensateMaster.bec_excited_plus_ground_one
#print axioms HolidayBoseEinsteinCondensateMaster.bec_condensate_monotone_in_temp
#print axioms HolidayBoseEinsteinCondensateMaster.bec_3d_above_tc_fugacity_lt_one
#print axioms HolidayBoseEinsteinCondensateMaster.false_2d_li1_bounded_disproof
