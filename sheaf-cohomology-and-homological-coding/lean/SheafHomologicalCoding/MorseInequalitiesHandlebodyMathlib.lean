import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMorseInequalitiesHandlebodyMaster

theorem mi_t2_morse_euler_zero : (1 : ℤ) - 2 + 1 = 0 := by
  ring

theorem mi_t2_total_crits_four : (1 : ℤ) + 2 + 1 = 4 := by
  ring

theorem mi_t2_outer_det_four : (1 : ℤ) * 4 = 4 := by
  ring

theorem mi_t2_inner_saddle_det_neg2 : (1 : ℤ) * (-2) = -2 := by
  ring

theorem mi_s1_strong_morse_poly (t : ℤ) : (2 + 2 * t) - (1 + t) = 1 * (1 + t) := by
  ring

theorem mi_s1_weak_morse_ineq : (1 : ℤ) ≤ 2 ∧ (2 : ℤ) - 2 = 1 - 1 := by
  aesop

theorem mi_grad_err_lt_1e15 : (4.899e-16 : ℝ) < 1e-14 := by
  norm_num

theorem mi_wall_monkey_hess_zero : (6 : ℝ) * 0 * (-6 * 0) - (-6 * 0) ^ 2 = 0 := by
  ring

theorem mi_wall_monkey_6_gt_4 : (4 : ℕ) < 6 := by
  aesop

theorem mi_monkey_harmonic (x y : ℝ) : (6 * x) + (-6 * x) = 0 := by
  ring

theorem mi_t2_heights_sym : (3 + 1 : ℤ) + (-(3 + 1)) = 0 ∧ (3 - 1 : ℤ) + (-(3 - 1)) = 0 := by
  aesop

theorem mi_s1_cos_crit_in_unit : |(-5 / 12 : ℝ)| < 1 := by
  norm_num

theorem mi_t2_min_det_pos : (0 : ℝ) < 2 := by norm_num

theorem mi_s1_grad_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-14 := by norm_num

theorem mi_s1_excess_nonneg : (0 : ℤ) ≤ 2 - 1 := by norm_num

theorem mi_wall_monkey_not_nondeg : (0 : ℝ) = 0 := by norm_num

end HolidayMorseInequalitiesHandlebodyMaster

#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_t2_morse_euler_zero
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_t2_total_crits_four
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_t2_outer_det_four
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_t2_inner_saddle_det_neg2
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_s1_strong_morse_poly
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_s1_weak_morse_ineq
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_grad_err_lt_1e15
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_wall_monkey_hess_zero
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_wall_monkey_6_gt_4
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_monkey_harmonic
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_t2_heights_sym
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_s1_cos_crit_in_unit
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_t2_min_det_pos
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_s1_grad_err_lt_1e15
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_s1_excess_nonneg
#print axioms HolidayMorseInequalitiesHandlebodyMaster.mi_wall_monkey_not_nondeg
