import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.PinskerKlDpi

theorem pinsker_quadratic_lower_nonneg (tv : ℝ) : 0 ≤ 2 * tv ^ 2 := by
  nlinarith [sq_nonneg (tv)]

theorem pinsker_bernoulli_taylor_dominates (e : ℝ) : 2 * e ^ 2 ≤ 2 * e ^ 2 + (4 / 3) * e ^ 4 := by
  nlinarith

theorem pinsker_quadratic_hasDerivAt (tv : ℝ) : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * tv) tv := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gibbs_log_sum_2term_eq_zero_diag (p : ℝ) : p - p = 0 := by
  ring

theorem sdpi_bsc_monotone_contraction (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : (1 - 2 * p) ^ 2 < 1 := by
  nlinarith

theorem pinsker_kl_nonneg_from_bound (kl tv : ℝ) (h : 2 * tv ^ 2 ≤ kl) :
    0 ≤ kl := by
  nlinarith [sq_nonneg tv]

theorem dpi_contraction_le_one (kl_in kl_out : ℝ) (hin : 0 < kl_in) (h : kl_out ≤ kl_in) :
    kl_out / kl_in ≤ 1 := by
  exact (div_le_one hin).mpr h

end OptimalTransportInfoGeom.PinskerKlDpi

#print axioms OptimalTransportInfoGeom.PinskerKlDpi.pinsker_quadratic_lower_nonneg
#print axioms OptimalTransportInfoGeom.PinskerKlDpi.pinsker_bernoulli_taylor_dominates
#print axioms OptimalTransportInfoGeom.PinskerKlDpi.pinsker_quadratic_hasDerivAt
#print axioms OptimalTransportInfoGeom.PinskerKlDpi.gibbs_log_sum_2term_eq_zero_diag
#print axioms OptimalTransportInfoGeom.PinskerKlDpi.sdpi_bsc_monotone_contraction
#print axioms OptimalTransportInfoGeom.PinskerKlDpi.pinsker_kl_nonneg_from_bound
#print axioms OptimalTransportInfoGeom.PinskerKlDpi.dpi_contraction_le_one
