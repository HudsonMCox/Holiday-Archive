import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.BrachistochroneCycloid

theorem cycloid_beltrami_trig_identity (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (1 - c) ^ 2 + s ^ 2 = 2 * (1 - c) := by
  linear_combination h

theorem cycloid_beltrami_constant_2r (R c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hc : 1 - c ≠ 0) : R * (1 - c) * (1 + (s / (1 - c)) ^ 2) = 2 * R := by
  grind

theorem cycloid_t_line_sq_exceeds_t_cyc_sq (pi : ℝ) : pi ^ 2 < pi ^ 2 + 4 := by
  aesop

theorem cycloid_endpoint_y_at_pi (R : ℝ) : R * (1 - (-1)) = 2 * R := by
  ring

theorem beltrami_speed_sq_nonneg (y yp : ℝ) (hy : 0 ≤ y) : 0 ≤ y * (1 + yp ^ 2) := by
  nlinarith [hy, mul_nonneg hy hy, sq_nonneg (y - yp), sq_nonneg (y + yp), sq_nonneg (y - y ^ 2), sq_nonneg (y + y ^ 2), sq_nonneg (y - y * yp), sq_nonneg (y + y * yp), sq_nonneg (y - yp ^ 2), sq_nonneg (y + yp ^ 2), sq_nonneg (yp - y ^ 2), sq_nonneg (yp + y ^ 2), sq_nonneg (yp - y * yp), sq_nonneg (yp + y * yp), sq_nonneg (yp - yp ^ 2), sq_nonneg (yp + yp ^ 2), sq_nonneg (y ^ 2 - y * yp), sq_nonneg (y ^ 2 + y * yp), sq_nonneg (y ^ 2 - yp ^ 2), sq_nonneg (y ^ 2 + yp ^ 2), sq_nonneg (y * yp - yp ^ 2), sq_nonneg (y * yp + yp ^ 2)]

theorem cycloid_beltrami_ratio_exact (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hc : 1 - c ≠ 0) :
    ((1 - c) ^ 2 + s ^ 2) / (1 - c) = 2 := by
  have h1 : (1 - c) ^ 2 + s ^ 2 = 2 * (1 - c) := by nlinarith
  rw [h1]
  field_simp

end MicrolocalGeometricPDEs.BrachistochroneCycloid

#print axioms MicrolocalGeometricPDEs.BrachistochroneCycloid.cycloid_beltrami_trig_identity
#print axioms MicrolocalGeometricPDEs.BrachistochroneCycloid.cycloid_beltrami_constant_2r
#print axioms MicrolocalGeometricPDEs.BrachistochroneCycloid.cycloid_t_line_sq_exceeds_t_cyc_sq
#print axioms MicrolocalGeometricPDEs.BrachistochroneCycloid.cycloid_endpoint_y_at_pi
#print axioms MicrolocalGeometricPDEs.BrachistochroneCycloid.beltrami_speed_sq_nonneg
#print axioms MicrolocalGeometricPDEs.BrachistochroneCycloid.cycloid_beltrami_ratio_exact
