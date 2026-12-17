import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.FubiniTonelliIterated

theorem fubini_poly_exact_3_4 : (3 : ℝ) * (1 / 3) * (1 / 2) + 2 * (1 / 2) * (1 / 4) = 3 / 4 := by
  ring

theorem fubini_cauchy_antisym (x y : ℝ) : (y ^ 2 - x ^ 2) = -(x ^ 2 - y ^ 2) := by
  ring

theorem fubini_wall_i1_minus_i2_double (p : ℝ) : p - (-p) = 2 * p := by
  ring

theorem fubini_denom_pos (t : ℝ) : 0 < t ^ 2 + 1 := by
  nlinarith

theorem fubini_l1_poly_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 3 * x ^ 2 * y + 2 * x * y ^ 3 := by positivity

end NoncommutativeNonlocal.FubiniTonelliIterated

#print axioms NoncommutativeNonlocal.FubiniTonelliIterated.fubini_poly_exact_3_4
#print axioms NoncommutativeNonlocal.FubiniTonelliIterated.fubini_cauchy_antisym
#print axioms NoncommutativeNonlocal.FubiniTonelliIterated.fubini_wall_i1_minus_i2_double
#print axioms NoncommutativeNonlocal.FubiniTonelliIterated.fubini_denom_pos
#print axioms NoncommutativeNonlocal.FubiniTonelliIterated.fubini_l1_poly_nonneg
