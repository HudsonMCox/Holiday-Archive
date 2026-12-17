import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.OptimisticMirrorGame

theorem vanilla_gda_bilinear_radius_expansion (x y eta : ℝ) : (x - eta * y) ^ 2 + (y + eta * x) ^ 2 = (1 + eta ^ 2) * (x ^ 2 + y ^ 2) := by
  ring

theorem extragradient_bilinear_exact_radius (x y eta : ℝ) : (x - eta * (y + eta * x)) ^ 2 + (y + eta * (x - eta * y)) ^ 2 = (1 - eta ^ 2 + eta ^ 4) * (x ^ 2 + y ^ 2) := by
  ring

theorem zero_sum_skew_bilinear_value_zero (p1 p2 p3 : ℝ) : p1 * (-p2 + p3) + p2 * (p1 - p3) + p3 * (-p1 + p2) = 0 := by
  ring

theorem minimax_duality_gap_nonneg (max_u min_v : ℝ) (h : min_v ≤ max_u) : 0 ≤ max_u - min_v := by
  positivity

theorem bregman_three_point_quadratic (x y z : ℝ) : (x - z) ^ 2 = (x - y) ^ 2 + (y - z) ^ 2 + 2 * (x - y) * (y - z) := by
  ring

theorem extragradient_telescoping_energy_drop (z0 zT sum_step : ℝ) (h : zT + sum_step ≤ z0) (hz : 0 ≤ zT) : sum_step ≤ z0 := by
  nlinarith

theorem extragradient_contraction_hasDerivAt (eta : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2 + t ^ 4) (-2 * eta + 4 * eta ^ 3) eta := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_extragradient_contracts_all_stepsizes : ¬ (∀ (eta : ℝ), 1 - eta ^ 2 + eta ^ 4 ≤ 1) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem extragradient_optimal_step_sqrt_half :
    1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num

theorem extragradient_strictly_beats_gda (eta : ℝ) (h0 : 0 < eta) (h1 : eta < 1) :
    1 - eta ^ 2 + eta ^ 4 < 1 + eta ^ 2 := by
  have hsq : 0 < eta ^ 2 := by nlinarith
  have hlt : eta ^ 2 < 1 := by nlinarith
  have h4 : eta ^ 4 < eta ^ 2 := by nlinarith
  linarith

theorem extragradient_lyapunov_drop_positive (eta r2 : ℝ) (h0 : 0 < eta) (h1 : eta < 1) (hr : 0 < r2) :
    (1 - eta ^ 2 + eta ^ 4) * r2 < r2 := by
  have hsq : 0 < eta ^ 2 := by nlinarith
  have hlt : eta ^ 2 < 1 := by nlinarith
  have h4 : eta ^ 4 < eta ^ 2 := by nlinarith
  have hf : 1 - eta ^ 2 + eta ^ 4 < 1 := by linarith
  nlinarith

theorem rps_uniform_nash_zero_payoff (q1 q2 q3 : ℝ) :
    (1 / 3 : ℝ) * (-q2 + q3) + (1 / 3 : ℝ) * (q1 - q3) + (1 / 3 : ℝ) * (-q1 + q2) = 0 := by
  ring

theorem false_vanilla_gda_converges_bilinear_disproof :
    ¬ (∀ eta : ℝ, eta ≠ 0 → 1 + eta ^ 2 < 1) := by
  intro h; have h1 := h 1 (by norm_num); norm_num at h1

end AlgebraicOptTensorRank.OptimisticMirrorGame

#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.vanilla_gda_bilinear_radius_expansion
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.extragradient_bilinear_exact_radius
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.zero_sum_skew_bilinear_value_zero
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.minimax_duality_gap_nonneg
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.bregman_three_point_quadratic
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.extragradient_telescoping_energy_drop
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.extragradient_contraction_hasDerivAt
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.false_extragradient_contracts_all_stepsizes
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.extragradient_optimal_step_sqrt_half
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.extragradient_strictly_beats_gda
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.extragradient_lyapunov_drop_positive
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.rps_uniform_nash_zero_payoff
#print axioms AlgebraicOptTensorRank.OptimisticMirrorGame.false_vanilla_gda_converges_bilinear_disproof
