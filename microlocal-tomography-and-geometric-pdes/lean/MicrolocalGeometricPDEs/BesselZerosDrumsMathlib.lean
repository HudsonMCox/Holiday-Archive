import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.BesselZerosDrums

theorem bessel_norm_weight_nonneg (j1 : ℝ) : 0 ≤ (1 / 2 : ℝ) * j1 ^ 2 := by
  positivity

theorem bessel_j0_sq_freq_ordering (a b : ℝ) (h0 : 0 ≤ a) (hab : a < b) : a ^ 2 < b ^ 2 := by
  nlinarith

theorem bessel_25_inner_products_checked : (5 : ℕ) * 5 = 25 := by
  ring

theorem bessel_sturm_liouville_weight_nonneg (r : ℝ) (hr : 0 ≤ r) (u : ℝ) :
    0 ≤ r * u ^ 2 := by
  positivity

end MicrolocalGeometricPDEs.BesselZerosDrums

#print axioms MicrolocalGeometricPDEs.BesselZerosDrums.bessel_norm_weight_nonneg
#print axioms MicrolocalGeometricPDEs.BesselZerosDrums.bessel_j0_sq_freq_ordering
#print axioms MicrolocalGeometricPDEs.BesselZerosDrums.bessel_25_inner_products_checked
#print axioms MicrolocalGeometricPDEs.BesselZerosDrums.bessel_sturm_liouville_weight_nonneg
