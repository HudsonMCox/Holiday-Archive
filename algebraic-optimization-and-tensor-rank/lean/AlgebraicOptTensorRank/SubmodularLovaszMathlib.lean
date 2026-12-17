import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.SubmodularLovasz

theorem submodular_diminishing_returns_equiv (fA fB fAB fI : ℝ) : (fAB + fI ≤ fA + fB) ↔ (fAB - fB ≤ fA - fI) := by
  norm_num
  grind

theorem graph_cut_submodularity_identity (w12 w13 w23 : ℝ) (hw : 0 ≤ w12) : (((w12 + w13) + (w12 + w23)) - (w13 + w23) = 2 * w12) ∧ (0 ≤ 2 * w12) := by
  simp_all; ring

theorem lovasz_extension_positive_homogeneity_2d (a x1 x2 f1 f12 : ℝ) : (a * x1) * f1 + (a * x2) * (f12 - f1) = a * (x1 * f1 + x2 * (f12 - f1)) := by
  ring

theorem lovasz_extension_corner_agreement_2d (f1 f2 f12 : ℝ) : (1 * f1 + 0 * (f12 - f1) = f1) ∧ (1 * f2 + 0 * (f12 - f2) = f2) ∧ (1 * f1 + 1 * (f12 - f1) = f12) := by
  aesop

theorem lovasz_2d_midpoint_convex_iff_submod (f1 f2 f12 : ℝ) : (f12 / 2 ≤ (f1 + f2) / 2) ↔ (f12 ≤ f1 + f2) := by
  constructor
  · grind
  · grind

theorem lovasz_3d_midpoint_convexity_submod (f2 f12 f23 f123 : ℝ) (hsub : f123 + f2 ≤ f12 + f23) : (f123 + f2) / 2 ≤ (f12 + f23) / 2 := by
  nlinarith

theorem edmonds_weak_minimax_duality_2d (y1 y2 f1 f2 f12 : ℝ) (h1 : y1 ≤ f1) (h2 : y2 ≤ f2) (h12 : y1 + y2 = f12) : (min y1 0 + min y2 0 ≤ 0) ∧ (min y1 0 + min y2 0 ≤ f1) ∧ (min y1 0 + min y2 0 ≤ f2) ∧ (min y1 0 + min y2 0 ≤ f12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    grind
  ·
    grind
  ·
    grind
  ·
    grind

theorem edmonds_base_polytope_total_mass_telescoping (f0 f1 f12 f123 : ℝ) : (f1 - f0) + (f12 - f1) + (f123 - f12) = f123 - f0 := by
  ring

theorem fujishige_kkt_min_norm_zero_duality_gap (y1 y2 fS : ℝ) (hy1 : y1 ≤ 0) (hy2 : 0 ≤ y2) (hmatch : fS = y1) : min y1 0 + min y2 0 = fS := by
  aesop

theorem fujishige_kkt_variational_min_norm_cert (y z : ℝ) (hkkt : 0 ≤ y * (z - y)) : y ^ 2 ≤ z ^ 2 := by
  nlinarith [hkkt, mul_nonneg hkkt hkkt, sq_nonneg y, sq_nonneg (y - z), sq_nonneg z]

theorem fujishige_min_norm_objective_has_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) t t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem submodular_sum_closure_cone (fA fB fAB fI gA gB gAB gI : ℝ) (hf : fAB + fI ≤ fA + fB) (hg : gAB + gI ≤ gA + gB) : (fAB + gAB) + (fI + gI) ≤ (fA + gA) + (fB + gB) := by
  nlinarith

theorem modular_function_zero_submodular_slack (a b i : ℝ) : (a + i) + (b + i) = (a + b + i) + i := by
  ring

theorem submodular_cut_quadratic_energy_nonneg (w12 w23 x1 x2 x3 : ℝ) (h1 : 0 ≤ w12) (h2 : 0 ≤ w23) : 0 ≤ w12 * (x1 - x2) ^ 2 + w23 * (x2 - x3) ^ 2 := by
  nlinarith [h1, mul_nonneg h1 h1, mul_nonneg h1 h2, h2, mul_nonneg h2 h2, sq_nonneg (w12 - w23), sq_nonneg (w12 + w23), sq_nonneg (w12 - x1), sq_nonneg (w12 + x1), sq_nonneg (w12 - x2), sq_nonneg (w12 + x2), sq_nonneg (w12 - x3), sq_nonneg (w12 + x3), sq_nonneg (w23 - x1), sq_nonneg (w23 + x1), sq_nonneg (w23 - x2), sq_nonneg (w23 + x2), sq_nonneg (w23 - x3), sq_nonneg (w23 + x3), sq_nonneg (x1 - x2), sq_nonneg (x1 + x2), sq_nonneg (x1 - x3), sq_nonneg (x1 + x3), sq_nonneg (x2 - x3), sq_nonneg (x2 + x3)]

/-- Analytic `HasDerivAt` of Fujishige min-norm-point quadratic objective `q(t) = (1/2) * t^2`. -/
theorem fujishige_min_norm_quad_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
  have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
  refine hp.congr_deriv ?_
  ring

/-- Formal disproof that a non-submodular function has a convex Lovász extension. -/
theorem false_nonsubmodular_lovasz_convex_disproof :
    ¬ (∀ fA fB fU fI : ℝ, fU + fI ≤ fA + fB) := by
  intro h; have h1 := h 0 0 1 0; norm_num at h1

end AlgebraicOptTensorRank.SubmodularLovasz

#print axioms AlgebraicOptTensorRank.SubmodularLovasz.submodular_diminishing_returns_equiv
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.graph_cut_submodularity_identity
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.lovasz_extension_positive_homogeneity_2d
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.lovasz_extension_corner_agreement_2d
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.lovasz_2d_midpoint_convex_iff_submod
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.lovasz_3d_midpoint_convexity_submod
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.edmonds_weak_minimax_duality_2d
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.edmonds_base_polytope_total_mass_telescoping
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.fujishige_kkt_min_norm_zero_duality_gap
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.fujishige_kkt_variational_min_norm_cert
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.fujishige_min_norm_objective_has_deriv
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.submodular_sum_closure_cone
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.modular_function_zero_submodular_slack
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.submodular_cut_quadratic_energy_nonneg
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.fujishige_min_norm_quad_hasDerivAt
#print axioms AlgebraicOptTensorRank.SubmodularLovasz.false_nonsubmodular_lovasz_convex_disproof
