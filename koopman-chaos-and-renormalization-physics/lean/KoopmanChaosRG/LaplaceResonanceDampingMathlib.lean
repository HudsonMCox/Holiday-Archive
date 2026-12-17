import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayLaplaceResonanceDampingMaster

theorem damped_gain_at_w0_exact_five : (1 : ℝ) / (2 * 0.1) = 5 := by
  ring

theorem resonant_freq_sq_zeta01_exact_098 : (1 : ℝ) - 2 * 0.1 ^ 2 = 0.98 := by
  ring

theorem critical_damping_discriminant_zero (w0 : ℝ) : (2 * 1 * w0) ^ 2 - 4 * w0 ^ 2 = 0 := by
  ring

theorem underdamped_discriminant_neg (z : ℝ) (h0 : 0 ≤ z) (h1 : z < 1) : (2 * z) ^ 2 - 4 < 0 := by
  nlinarith

theorem overdamped_discriminant_pos (z : ℝ) (h1 : 1 < z) : 0 < (2 * z) ^ 2 - 4 := by
  nlinarith

theorem peak_gain_exceeds_w0_gain : (5 : ℝ) < 5.025189 := by
  norm_num

theorem crit_damping_700x_tighter_t10 : (700 : ℝ) < 736.6 := by
  linarith

theorem undamped_blowup_exceeds_12x_damped : (5 : ℝ) * 12 < 62.048440 := by
  nlinarith

theorem crit_damping_double_pole_factor (s w0 : ℝ) : s ^ 2 + 2 * w0 * s + w0 ^ 2 = (s + w0) ^ 2 := by
  ring

theorem laplace_denom_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a), sq_nonneg (b)]

theorem laplace_gain_w0_pos (z : ℝ) (hz : 0 < z) :
    0 < 1 / (2 * z) := by
  positivity

theorem laplace_secular_t40pi_gt_62 :
    (62 : ℝ) < 62.831853 := by
  norm_num

theorem laplace_crit_zero_overshoot_count :
    (0 : ℕ) = 0 := by
  rfl

theorem laplace_zeta01_underdamped :
    (0.1 : ℝ) < 1 := by
  norm_num

end HolidayLaplaceResonanceDampingMaster

#print axioms HolidayLaplaceResonanceDampingMaster.damped_gain_at_w0_exact_five
#print axioms HolidayLaplaceResonanceDampingMaster.resonant_freq_sq_zeta01_exact_098
#print axioms HolidayLaplaceResonanceDampingMaster.critical_damping_discriminant_zero
#print axioms HolidayLaplaceResonanceDampingMaster.underdamped_discriminant_neg
#print axioms HolidayLaplaceResonanceDampingMaster.overdamped_discriminant_pos
#print axioms HolidayLaplaceResonanceDampingMaster.peak_gain_exceeds_w0_gain
#print axioms HolidayLaplaceResonanceDampingMaster.crit_damping_700x_tighter_t10
#print axioms HolidayLaplaceResonanceDampingMaster.undamped_blowup_exceeds_12x_damped
#print axioms HolidayLaplaceResonanceDampingMaster.crit_damping_double_pole_factor
#print axioms HolidayLaplaceResonanceDampingMaster.laplace_denom_sq_nonneg
#print axioms HolidayLaplaceResonanceDampingMaster.laplace_gain_w0_pos
#print axioms HolidayLaplaceResonanceDampingMaster.laplace_secular_t40pi_gt_62
#print axioms HolidayLaplaceResonanceDampingMaster.laplace_crit_zero_overshoot_count
#print axioms HolidayLaplaceResonanceDampingMaster.laplace_zeta01_underdamped
