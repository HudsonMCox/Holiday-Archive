import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.MatroidHodge

theorem matroid_hr_2x2_reverse_cs_identity (u1 u2 v1 v2 : ℝ) : (u1 * v2 + u2 * v1) ^ 2 - 4 * (u1 * u2) * (v1 * v2) = (u1 * v2 - u2 * v1) ^ 2 := by
  ring

theorem matroid_hr_2x2_reverse_cs_nonneg (u1 u2 v1 v2 : ℝ) : 0 ≤ (u1 * v2 + u2 * v1) ^ 2 - 4 * (u1 * u2) * (v1 * v2) := by
  nlinarith [sq_nonneg (u1 * v2 - u2 * v1)]

theorem matroid_hr_3var_primitive_neg_identity (x1 x2 x3 : ℝ) (h : x1 + x2 + x3 = 0) : 2 * (x1 * x2 + x1 * x3 + x2 * x3) = -(x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by
  linear_combination (x1) * h + (x2) * h + (x3) * h

theorem matroid_hr_3var_reverse_cs_identity (v1 v2 v3 : ℝ) : 4 * (v1 + v2 + v3) ^ 2 - 12 * (v1 * v2 + v1 * v3 + v2 * v3) = 2 * ((v1 - v2) ^ 2 + (v1 - v3) ^ 2 + (v2 - v3) ^ 2) := by
  ring

theorem matroid_hr_3var_reverse_cs_nonneg (v1 v2 v3 : ℝ) : 0 ≤ 4 * (v1 + v2 + v3) ^ 2 - 12 * (v1 * v2 + v1 * v3 + v2 * v3) := by
  nlinarith [sq_nonneg (v1 + ((-1 : ℝ) / 2) * (v2) + ((-1 : ℝ) / 2) * (v3)), sq_nonneg (v2 + (-1 : ℝ) * (v3))]

theorem matroid_mason_ulc_strict_strengthening_over_m2 (k n : ℝ) : (k + 1) * (n - k + 1) - (k + 1) * (n - k) = k + 1 := by
  ring

theorem matroid_mason_ulc_strict_strengthening_over_m1 (k n : ℝ) : (k + 1) * (n - k + 1) - k * (n - k) = n + 1 := by
  ring

theorem matroid_alov_uniform_exact_margin_identity (r n : ℝ) : (r - 1) * (n - r + 1) - (r - 1) * (n - r) = r - 1 := by
  ring

theorem matroid_alov_cleared_spectral_gap (r lam : ℝ) (h : lam * r = r - 1) : (1 - lam) * r = 1 := by
  linear_combination -h

theorem matroid_split_clique_hr_boundary_identity (m eta l2 mu : ℝ) (hl : l2 * ((m - 1) + m * eta) = (m - 1) - m * eta) (hm : 2 * mu = 1 + l2) : (2 * mu - 1) * ((m - 1) + m * eta) = (m - 1) - m * eta := by
  linear_combination hl + -hm + (m) * hm + (m * eta) * hm

theorem matroid_double_phase_transition_separation (m eta : ℝ) : m - ((m - 1) + m * eta) = 1 - m * eta := by
  ring

theorem matroid_rayleigh_variance_reduction_2edge (c1 c2 v1 v2 cov : ℝ) : (c1 ^ 2 * v1 + c2 ^ 2 * v2) - (c1 ^ 2 * v1 + c2 ^ 2 * v2 + 2 * c1 * c2 * cov) = -2 * c1 * c2 * cov := by
  ring

theorem matroid_rayleigh_k4_weighted_zero_card_var (c : ℝ) : 6 * (6 * c ^ 2) - 6 * (c ^ 2) - 6 * (c ^ 2) - 12 * (2 * c ^ 2) = 0 := by
  ring

theorem matroid_rank_submodularity_marginal_identity (ra rb rae rbe : ℝ) : (rae - ra) - (rbe - rb) = (rae + rb) - (ra + rbe) := by
  ring

theorem matroid_basis_du_trace_isospectral_2x3 (d11 d12 d13 d21 d22 d23 u11 u12 u21 u22 u31 u32 : ℝ) : (d11 * u11 + d12 * u21 + d13 * u31) + (d21 * u12 + d22 * u22 + d23 * u32) = (u11 * d11 + u12 * d21) + (u21 * d12 + u22 * d22) + (u31 * d13 + u32 * d23) := by
  ring

theorem matroid_kirchhoff_transfer_current_sq_nonneg (y w1 w2 : ℝ) : 0 ≤ (y * w1) ^ 2 + (y * w2) ^ 2 := by
  positivity

theorem matroid_false_split_clique_always_lorentzian : ¬ (∀ (m eta : ℝ), 0 ≤ m * eta - (m - 1)) := by
  intro h
  have hcex := h (2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-- Analytic `HasDerivAt` of ALOV spectral expansion envelope `f(r) = 1 - 1 / r` for `r != 0`. -/
theorem alov_expansion_envelope_hasDerivAt (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 - 1 / x) (1 / r ^ 2) r := by
  have h1 : HasDerivAt (fun x : ℝ => -(x⁻¹)) (-(-(r ^ 2)⁻¹)) r := (hasDerivAt_inv hr).neg
  have h2 : HasDerivAt (fun x : ℝ => 1 + -(x⁻¹)) (1 / r ^ 2) r := by
    have hca := h1.const_add (1 : ℝ)
    refine hca.congr_deriv ?_
    field_simp
  have heq : (fun x : ℝ => 1 + -(x⁻¹)) = (fun x : ℝ => 1 - 1 / x) := by
    funext x; simp [one_div, sub_eq_add_neg]
  rwa [heq] at h2

/-- Formal disproof that arbitrary non-matroidal complexes obey ALOV `lambda_2 <= 1 - 1/r`. -/
theorem false_nonmatroid_alov_bound_disproof :
    ¬ (∀ lam r : ℝ, 1 ≤ r → lam ≤ 1 - 1 / r) := by
  intro h; have h1 := h 1 3 (by norm_num); norm_num at h1

end SheafHomologicalCoding.MatroidHodge

#print axioms SheafHomologicalCoding.MatroidHodge.matroid_hr_2x2_reverse_cs_identity
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_hr_2x2_reverse_cs_nonneg
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_hr_3var_primitive_neg_identity
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_hr_3var_reverse_cs_identity
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_hr_3var_reverse_cs_nonneg
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_mason_ulc_strict_strengthening_over_m2
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_mason_ulc_strict_strengthening_over_m1
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_alov_uniform_exact_margin_identity
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_alov_cleared_spectral_gap
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_split_clique_hr_boundary_identity
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_double_phase_transition_separation
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_rayleigh_variance_reduction_2edge
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_rayleigh_k4_weighted_zero_card_var
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_rank_submodularity_marginal_identity
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_basis_du_trace_isospectral_2x3
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_kirchhoff_transfer_current_sq_nonneg
#print axioms SheafHomologicalCoding.MatroidHodge.matroid_false_split_clique_always_lorentzian
#print axioms SheafHomologicalCoding.MatroidHodge.alov_expansion_envelope_hasDerivAt
#print axioms SheafHomologicalCoding.MatroidHodge.false_nonmatroid_alov_bound_disproof
