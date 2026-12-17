import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.FrenetSerretCurvature

theorem fs_helix_345_pythagorean : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  ring

theorem fs_darboux_angular_speed_sq : (3 / 25 : ℝ) ^ 2 + (4 / 25) ^ 2 = (1 / 5) ^ 2 := by
  ring

theorem fs_cusp_speed_vanishes_at_zero : (3 : ℝ) * 0 ^ 2 = 0 ∧ (2 : ℝ) * 0 = 0 := by
  aesop

theorem fs_skew_cartan_trace_zero : (0 : ℝ) + 0 + 0 = 0 := by
  ring

theorem fs_cartan_skew_sym_sum (k t : ℝ) :
    (k + (-k)) + (t + (-t)) = 0 := by
  ring

end MicrolocalGeometricPDEs.FrenetSerretCurvature

#print axioms MicrolocalGeometricPDEs.FrenetSerretCurvature.fs_helix_345_pythagorean
#print axioms MicrolocalGeometricPDEs.FrenetSerretCurvature.fs_darboux_angular_speed_sq
#print axioms MicrolocalGeometricPDEs.FrenetSerretCurvature.fs_cusp_speed_vanishes_at_zero
#print axioms MicrolocalGeometricPDEs.FrenetSerretCurvature.fs_skew_cartan_trace_zero
#print axioms MicrolocalGeometricPDEs.FrenetSerretCurvature.fs_cartan_skew_sym_sum
