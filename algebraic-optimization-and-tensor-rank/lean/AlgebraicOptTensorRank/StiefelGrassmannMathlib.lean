import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.StiefelGrassmann

theorem stiefel_grassmann_fiber_dim_exact (n p : ℝ) : 2 * (n * p - p * (p + 1) / 2) = 2 * (p * (n - p)) + p * (p - 1) := by
  ring

theorem cayley_2d_exact_orthogonality (w : ℝ) : ((1 - w ^ 2) ^ 2 + (2 * w) ^ 2 = (1 + w ^ 2) ^ 2) ∧ ((1 - w ^ 2) * (2 * w) + (-2 * w) * (1 - w ^ 2) = 0) := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem cayley_3d_rodrigues_col_norms_exact (a b c : ℝ) : ((1 + a ^ 2 - b ^ 2 - c ^ 2) ^ 2 + (2 * (a * b + c)) ^ 2 + (2 * (a * c - b)) ^ 2 = (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2) ∧ ((2 * (a * b - c)) ^ 2 + (1 - a ^ 2 + b ^ 2 - c ^ 2) ^ 2 + (2 * (b * c + a)) ^ 2 = (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2) := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem cayley_3d_rodrigues_col_orthog_exact (a b c : ℝ) : ((1 + a ^ 2 - b ^ 2 - c ^ 2) * (2 * (a * b - c)) + (2 * (a * b + c)) * (1 - a ^ 2 + b ^ 2 - c ^ 2) + (2 * (a * c - b)) * (2 * (b * c + a)) = 0) ∧ ((1 + a ^ 2 - b ^ 2 - c ^ 2) * (2 * (a * c + b)) + (2 * (a * b + c)) * (2 * (b * c - a)) + (2 * (a * c - b)) * (1 - a ^ 2 - b ^ 2 + c ^ 2) = 0) := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem grassmann_horizontal_proj_exact (x1 x2 g1 g2 : ℝ) (hx : x1 ^ 2 + x2 ^ 2 = 1) : x1 * (g1 - x1 * (x1 * g1 + x2 * g2)) + x2 * (g2 - x2 * (x1 * g1 + x2 * g2)) = 0 := by
  linear_combination -(x1 * g1) * hx + -(x2 * g2) * hx

theorem wen_yin_woodbury_cayley_exact (t u v x y : ℝ) (hsolve : (1 + t * v * u / 2) * y = v * x) : (1 + t * u * v / 2) * (x - t * u * y) = (1 - t * u * v / 2) * x := by
  grind

theorem cayley_2d_norm_preservation_exact (w x1 x2 : ℝ) : ((1 - w ^ 2) * x1 - (2 * w) * x2) ^ 2 + ((2 * w) * x1 + (1 - w ^ 2) * x2) ^ 2 = (1 + w ^ 2) ^ 2 * (x1 ^ 2 + x2 ^ 2) := by
  ring

theorem brockett_rayleigh_stationarity_exact (lam x1 x2 : ℝ) (hx : x1 ^ 2 + x2 ^ 2 = 1) : (lam * x1 - x1 * (x1 * (lam * x1) + x2 * (lam * x2)) = 0) ∧ (lam * x2 - x2 * (x1 * (lam * x1) + x2 * (lam * x2)) = 0) := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem grassmann_chordal_proj_exact_relation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : s ^ 2 = (1 - c) * (1 + c) := by
  linear_combination hcs

theorem grassmann_chordal_proj_sandwich (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : (1 - c ≤ 1 - c ^ 2) ∧ (1 - c ^ 2 ≤ 2 * (1 - c)) := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem grassmann_o2_projector_gauge_invariance (u1 u2 c s : ℝ) (hq : c ^ 2 + s ^ 2 = 1) : (u1 * c + u2 * s) ^ 2 + (-u1 * s + u2 * c) ^ 2 = u1 ^ 2 + u2 ^ 2 := by
  linear_combination (u1 ^ 2) * hq + (u2 ^ 2) * hq

theorem euclidean_tangent_step_drift_exact (x1 x2 d1 d2 t : ℝ) (hx : x1 ^ 2 + x2 ^ 2 = 1) (htan : x1 * d1 + x2 * d2 = 0) : (x1 + t * d1) ^ 2 + (x2 + t * d2) ^ 2 - 1 = t ^ 2 * (d1 ^ 2 + d2 ^ 2) := by
  linear_combination hx + (2 * t) * htan

theorem wen_yin_2p_vs_n_cubic_dominance : (512 * (16 ^ 3) = 128 ^ 3) ∧ (16 ^ 3 < 128 ^ 3) := by
  aesop

theorem false_euclidean_step_preserves_stiefel_norm : ¬ (∀ (t d : ℝ), 1 + t ^ 2 * d ^ 2 ≤ 1) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-- Analytic `HasDerivAt` of Cayley 1D rational factor `c(t) = (1 - t^2) / (1 + t^2)` at `t = 0` equals `0`. -/
theorem cayley_cos_curve_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (1 + t ^ 2)) 0 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
    have hp : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * (0 : ℝ) ^ (2 - 1))) 0 := (hasDerivAt_pow 2 0).neg
    have hca := hp.const_add (1 : ℝ)
    have heq : (fun t : ℝ => 1 + -(t ^ 2)) = (fun t : ℝ => 1 - t ^ 2) := by
      funext t; ring
    rw [heq] at hca
    simpa using hca
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
  have hdiv := h1.div h2 (by norm_num)
  refine hdiv.congr_deriv ?_
  norm_num

/-- Formal disproof that Euclidean step `X - tau * G` preserves `X^T X = I` for nonzero tangent step. -/
theorem false_euclidean_step_preserves_stiefel_disproof :
    ¬ (∀ tau g : ℝ, tau ≠ 0 → g ≠ 0 → 1 + (tau * g) ^ 2 = 1) := by
  intro h; have h1 := h 1 1 (by norm_num) (by norm_num); norm_num at h1

end AlgebraicOptTensorRank.StiefelGrassmann

#print axioms AlgebraicOptTensorRank.StiefelGrassmann.stiefel_grassmann_fiber_dim_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.cayley_2d_exact_orthogonality
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.cayley_3d_rodrigues_col_norms_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.cayley_3d_rodrigues_col_orthog_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.grassmann_horizontal_proj_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.wen_yin_woodbury_cayley_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.cayley_2d_norm_preservation_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.brockett_rayleigh_stationarity_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.grassmann_chordal_proj_exact_relation
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.grassmann_chordal_proj_sandwich
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.grassmann_o2_projector_gauge_invariance
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.euclidean_tangent_step_drift_exact
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.wen_yin_2p_vs_n_cubic_dominance
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.false_euclidean_step_preserves_stiefel_norm
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.cayley_cos_curve_hasDerivAt_zero
#print axioms AlgebraicOptTensorRank.StiefelGrassmann.false_euclidean_step_preserves_stiefel_disproof
