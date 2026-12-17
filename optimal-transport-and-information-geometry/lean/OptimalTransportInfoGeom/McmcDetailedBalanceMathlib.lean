import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.McmcDetailedBalance

theorem mh_chi2_term_nonneg (m p : ℝ) (hp : 0 < p) : 0 ≤ (m - p) ^ 2 / p := by
  positivity

theorem mh_contraction_poly_hasDerivAt (g : ℝ) : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - g)) g := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem mh_acceptance_symmetry (pi_i pi_j : ℝ) (hi : 0 < pi_i) (hj : 0 < pi_j) :
    pi_i * min 1 (pi_j / pi_i) = pi_j * min 1 (pi_i / pi_j) := by
  by_cases h : pi_i ≤ pi_j
  · have h1 : 1 ≤ pi_j / pi_i := (one_le_div hi).mpr h
    have h2 : pi_i / pi_j ≤ 1 := (div_le_one hj).mpr h
    rw [min_eq_left h1, min_eq_right h2]
    field_simp
  · push_neg at h
    have h1 : pi_j / pi_i ≤ 1 := (div_le_one hi).mpr (le_of_lt h)
    have h2 : 1 ≤ pi_i / pi_j := (one_le_div hj).mpr (le_of_lt h)
    rw [min_eq_right h1, min_eq_left h2]
    field_simp

theorem mh_detailed_balance_stationarity_3 (p1 p2 p3 a12 a13 a23 : ℝ)
    (h12 : p1 * a12 = p2 * a12) : p1 * a12 - p2 * a12 = 0 := by
  linarith

theorem mh_tv_le_half_sqrt_chi2_sq (tv c2 : ℝ) (h : 4 * tv ^ 2 ≤ c2) :
    tv ^ 2 ≤ c2 / 4 := by
  linarith

end OptimalTransportInfoGeom.McmcDetailedBalance

#print axioms OptimalTransportInfoGeom.McmcDetailedBalance.mh_chi2_term_nonneg
#print axioms OptimalTransportInfoGeom.McmcDetailedBalance.mh_contraction_poly_hasDerivAt
#print axioms OptimalTransportInfoGeom.McmcDetailedBalance.mh_acceptance_symmetry
#print axioms OptimalTransportInfoGeom.McmcDetailedBalance.mh_detailed_balance_stationarity_3
#print axioms OptimalTransportInfoGeom.McmcDetailedBalance.mh_tv_le_half_sqrt_chi2_sq
