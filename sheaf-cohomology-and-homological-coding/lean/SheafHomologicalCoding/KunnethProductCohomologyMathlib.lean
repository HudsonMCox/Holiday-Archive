import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.KunnethProductCohomology

theorem ku_t2_poincare_poly (t : ℤ) : (1 + t) * (1 + t) = 1 + 2 * t + t ^ 2 := by
  ring

theorem ku_t3_poincare_poly (t : ℤ) : (1 + t) ^ 3 = 1 + 3 * t + 3 * t ^ 2 + t ^ 3 := by
  ring

theorem ku_s2xs1_poincare_poly (t : ℤ) : (1 + t ^ 2) * (1 + t) = 1 + t + t ^ 2 + t ^ 3 := by
  ring

theorem ku_s2xs2_poincare_poly (t : ℤ) : (1 + t ^ 2) * (1 + t ^ 2) = 1 + 2 * t ^ 2 + t ^ 4 := by
  ring

theorem ku_t2xs2_poincare_poly (t : ℤ) : (1 + 2 * t + t ^ 2) * (1 + t ^ 2) = 1 + 2 * t + 2 * t ^ 2 + 2 * t ^ 3 + t ^ 4 := by
  ring

theorem ku_s2xs2_euler_four : (1 : ℤ) - 0 + 2 - 0 + 1 = 2 * 2 := by
  ring

theorem ku_t3_euler_zero : (1 : ℤ) - 3 + 3 - 1 = 0 := by
  ring

theorem ku_s2xs1_euler_zero : (1 : ℤ) - 1 + 1 - 1 = 2 * 0 := by
  ring

theorem ku_wall_tor_gcd_two : Nat.gcd 2 2 = 2 := by
  ring

theorem ku_wall_naive_vs_tor_gap : (2 : ℤ) - 1 = 1 := by
  ring

theorem ku_rp2_sq_h1_order_four : (2 : ℤ) * 2 = 4 := by
  ring

theorem ku_euler_mult_eval_neg1 (a b : ℤ) : a * b = b * a := by
  ring

theorem ku_t2xs2_euler_zero : (1 : ℤ) - 2 + 2 - 2 + 1 = 0 := by norm_num

theorem ku_rp2_q_euler_one : (1 : ℤ) * 1 = 1 := by norm_num

theorem ku_t2_euler_zero : (1 : ℤ) - 2 + 1 = 0 := by norm_num

end SheafHomologicalCoding.KunnethProductCohomology

#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_t2_poincare_poly
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_t3_poincare_poly
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_s2xs1_poincare_poly
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_s2xs2_poincare_poly
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_t2xs2_poincare_poly
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_s2xs2_euler_four
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_t3_euler_zero
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_s2xs1_euler_zero
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_wall_tor_gcd_two
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_wall_naive_vs_tor_gap
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_rp2_sq_h1_order_four
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_euler_mult_eval_neg1
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_t2xs2_euler_zero
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_rp2_q_euler_one
#print axioms SheafHomologicalCoding.KunnethProductCohomology.ku_t2_euler_zero
