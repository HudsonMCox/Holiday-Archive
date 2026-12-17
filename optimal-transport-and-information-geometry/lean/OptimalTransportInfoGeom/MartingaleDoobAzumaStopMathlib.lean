import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.MartingaleDoobAzumaStop

theorem mart_harmonic_win_prob (k N : ℝ) : ((k - 1) / N + (k + 1) / N) / 2 = k / N := by
  ring

theorem mart_absorption_time_recurrence (k N : ℝ) : 1 + ((k - 1) * (N - (k - 1)) + (k + 1) * (N - (k + 1))) / 2 = k * (N - k) := by
  ring

theorem mart_doob_ost_exact (k N : ℝ) (hN : N ≠ 0) : N * (k / N) + 0 * (1 - k / N) = k := by
  field_simp; ring

theorem mart_absorption_max_25 (k : ℝ) : k * (10 - k) ≤ 25 := by
  nlinarith [sq_nonneg (1 + ((-1 : ℝ) / 5) * (k))]

theorem mart_azuma_exponent_32 : (16 : ℝ) ^ 2 / (2 * 40) = 16 / 5 := by
  ring

theorem mart_wall_unbounded_ost_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem mart_absorption_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => x * (10 - x)) (10 - 2 * k) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem mart_absorption_complete_sq (k : ℝ) : 25 - k * (10 - k) = (k - 5) ^ 2 := by
  ring

end OptimalTransportInfoGeom.MartingaleDoobAzumaStop

#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_harmonic_win_prob
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_absorption_time_recurrence
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_doob_ost_exact
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_absorption_max_25
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_azuma_exponent_32
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_wall_unbounded_ost_gap_one
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_absorption_hasDerivAt
#print axioms OptimalTransportInfoGeom.MartingaleDoobAzumaStop.mart_absorption_complete_sq
