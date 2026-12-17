import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.MorseInequalitiesHandlebody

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

theorem mi_wall_monkey_hess_zero : (6 : ℝ) * 0 * (-6 * 0) - (-6 * 0) ^ 2 = 0 := by
  ring

theorem mi_monkey_harmonic (x y : ℝ) : (6 * x) + (-6 * x) = 0 := by
  ring

theorem mi_t2_heights_sym : (3 + 1 : ℤ) + (-(3 + 1)) = 0 ∧ (3 - 1 : ℤ) + (-(3 - 1)) = 0 := by
  aesop

theorem mi_s1_cos_crit_in_unit : |(-5 / 12 : ℝ)| < 1 := by
  norm_num

theorem mi_s1_excess_nonneg : (0 : ℤ) ≤ 2 - 1 := by norm_num

end SheafHomologicalCoding.MorseInequalitiesHandlebody

#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_t2_morse_euler_zero
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_t2_total_crits_four
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_t2_outer_det_four
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_t2_inner_saddle_det_neg2
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_s1_strong_morse_poly
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_s1_weak_morse_ineq
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_wall_monkey_hess_zero
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_monkey_harmonic
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_t2_heights_sym
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_s1_cos_crit_in_unit
#print axioms SheafHomologicalCoding.MorseInequalitiesHandlebody.mi_s1_excess_nonneg
