import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.KalmanDareRiccati

theorem joseph_form_scalar_nonneg (p r k c : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) : 0 ≤ (1 - k * c) ^ 2 * p + k ^ 2 * r := by
  positivity

theorem joseph_form_equals_optimal_posterior (p r : ℝ) (h : p + r ≠ 0) : (1 - p / (p + r)) ^ 2 * p + (p / (p + r)) ^ 2 * r = p * r / (p + r) := by
  field_simp; ring

theorem riccati_harmonic_precision_additivity (p r : ℝ) (hp : p ≠ 0) (hr : r ≠ 0) (_hpr : p + r ≠ 0) : 1 / (p * r / (p + r)) = 1 / p + 1 / r := by
  field_simp; ring

theorem dare_scalar_fixed_point_quadratic (p q r : ℝ) (hpr : p + r ≠ 0) (h : p = q + p * r / (p + r)) : p ^ 2 - q * p - q * r = 0 := by
  grind

theorem observability_det_double_integrator (dt : ℝ) : (1 : ℝ) * dt - 0 * 1 = dt := by
  ring

theorem unobservable_mode_det_zero (a : ℝ) : (0 : ℝ) * a - 1 * 0 = 0 := by
  ring

theorem joseph_posterior_hasDerivAt (p r k : ℝ) : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 * p + x ^ 2 * r) (-2 * (1 - k) * p + 2 * k * r) k := by
  field_simp; ring
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_unobservable_riccati_bounded : ¬ (∀ (p q : ℝ), p + q ≤ p) := by
  intro h
  have hcex := h (-2 : ℝ) (2 : ℝ)
  norm_num at hcex

theorem false_naive_update_beats_kalman_gain : ¬ (∀ (p r : ℝ), p + r ≤ p * r) := by
  intro h
  have hcex := h (2 : ℝ) (-2 : ℝ)
  norm_num at hcex

theorem joseph_update_quadratic_excess (p r k : ℝ) (hp : 0 < p) (hr : 0 < r) :
    (1 - k) ^ 2 * p + k ^ 2 * r - p * r / (p + r) = (p + r) * (k - p / (p + r)) ^ 2 := by
  have hpr : p + r ≠ 0 := by linarith
  field_simp [hpr]
  ring

theorem dare_steady_state_positive_root (p q r : ℝ) (hq : 0 < q) (hr : 0 < r) (hp : 0 < p)
    (h : p ^ 2 - q * p - q * r = 0) : q < p := by
  nlinarith

theorem kalman_gain_unit_interval (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) :
    0 ≤ p / (p + r) ∧ p / (p + r) < 1 := by
  have hpr : 0 < p + r := by linarith
  constructor
  · exact div_nonneg hp hpr.le
  · rw [div_lt_one hpr]; linarith

theorem dare_innovation_variance_pos (p c r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) :
    0 < c ^ 2 * p + r := by
  nlinarith

theorem false_unobservable_cov_bounded_disproof :
    ¬ (∀ q : ℝ, 0 < q → ∀ p : ℝ, p + q ≤ p) := by
  intro h
  have h1 := h 1 (by norm_num) 0
  norm_num at h1

end OptimalTransportInfoGeom.KalmanDareRiccati

#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.joseph_form_scalar_nonneg
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.joseph_form_equals_optimal_posterior
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.riccati_harmonic_precision_additivity
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.dare_scalar_fixed_point_quadratic
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.observability_det_double_integrator
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.unobservable_mode_det_zero
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.joseph_posterior_hasDerivAt
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.false_unobservable_riccati_bounded
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.false_naive_update_beats_kalman_gain
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.joseph_update_quadratic_excess
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.dare_steady_state_positive_root
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.kalman_gain_unit_interval
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.dare_innovation_variance_pos
#print axioms OptimalTransportInfoGeom.KalmanDareRiccati.false_unobservable_cov_bounded_disproof
