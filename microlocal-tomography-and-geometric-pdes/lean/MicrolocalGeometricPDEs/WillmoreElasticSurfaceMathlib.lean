import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.WillmoreElasticSurface

theorem sphere_willmore_scale_invariant (R : ℝ) (hR : R ≠ 0) : (1 / R) ^ 2 * (4 * R ^ 2) = 4 := by
  grind

theorem umbilic_curvature_am_gm_ineq (k1 k2 : ℝ) : k1 * k2 ≤ ((k1 + k2) / 2) ^ 2 := by
  nlinarith [sq_nonneg (k1 - k2)]

theorem willmore_trace_free_second_fund_nonneg (k1 k2 : ℝ) : 0 ≤ ((k1 - k2) / 2) ^ 2 := by
  positivity

theorem willmore_gauss_bonnet_split_identity (k1 k2 : ℝ) : ((k1 + k2) / 2) ^ 2 - k1 * k2 = ((k1 - k2) / 2) ^ 2 := by
  ring

theorem clifford_torus_min_achieved_at_sq2 : (2 : ℝ) ^ 2 / (2 - 1) = 4 := by
  ring

theorem clifford_torus_excess_exact_square (u : ℝ) (hu : u ≠ 1) : u ^ 2 / (u - 1) - 4 = (u - 2) ^ 2 / (u - 1) := by
  field_simp; ring

theorem mean_curvature_square_nonneg (H : ℝ) : 0 ≤ H ^ 2 := by
  nlinarith [sq_nonneg (H)]

theorem conformal_inversion_preserves_umbilic (k : ℝ) : (k - k) ^ 2 = 0 := by
  ring

theorem horn_torus_denominator_vanishes : (1 : ℝ) ^ 2 - 1 = 0 := by
  ring

theorem clifford_willmore_numerator_hasDerivAt (u : ℝ) : HasDerivAt (fun x : ℝ => (x - 2) ^ 2) (2 * (u - 2)) u := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem willmore_clifford_excess_nonneg (u : ℝ) (hu : 1 < u) :
    0 ≤ (u - 2) ^ 2 / (u - 1) := by
  have h1 : 0 < u - 1 := by linarith
  positivity

theorem willmore_sphere_strictly_pos : (0 : ℝ) < 4 * Real.pi := by positivity

theorem false_torus_willmore_below_clifford_disproof :
    ¬ (∀ u : ℝ, 1 < u → u ^ 2 / (u - 1) < 4) := by
  intro h; have h1 := h 2 (by norm_num); norm_num at h1

end MicrolocalGeometricPDEs.WillmoreElasticSurface

#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.sphere_willmore_scale_invariant
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.umbilic_curvature_am_gm_ineq
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.willmore_trace_free_second_fund_nonneg
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.willmore_gauss_bonnet_split_identity
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.clifford_torus_min_achieved_at_sq2
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.clifford_torus_excess_exact_square
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.mean_curvature_square_nonneg
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.conformal_inversion_preserves_umbilic
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.horn_torus_denominator_vanishes
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.clifford_willmore_numerator_hasDerivAt
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.willmore_clifford_excess_nonneg
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.willmore_sphere_strictly_pos
#print axioms MicrolocalGeometricPDEs.WillmoreElasticSurface.false_torus_willmore_below_clifford_disproof
