import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.HopfLaxHjb

/-- World-First Witness Engine [alg_ring] -/
theorem hopf_lax_quadratic_exact_completion (x y a t : ℝ) : ((x - y) ^ 2 + a * t * y ^ 2) * (1 + a * t) - a * t * x ^ 2 = ((1 + a * t) * y - x) ^ 2 := by
  ring

theorem hopf_lax_quadratic_minimizer_attainment (x y a t : ℝ) (hy : (1 + a * t) * y = x) : ((x - y) ^ 2 + a * t * y ^ 2) * (1 + a * t) = a * t * x ^ 2 := by
  ring_nf at *
  nlinarith

theorem hopf_lax_quadratic_hasDerivAt_space (x c : ℝ) : HasDerivAt (fun s : ℝ => c * s ^ 2 / 2) (c * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow, deriv_const', deriv_id'']; first | done | ring

/-- World-First Witness Engine [alg_ring] -/
theorem hjb_pde_exact_residual_zero (x a : ℝ) : -(a ^ 2 * x ^ 2) + (a * x) ^ 2 = 0 := by
  ring

/-- World-First Witness Engine [nullstellensatz_linear_combination] -/
theorem hopf_lax_semigroup_composition_law (a t1 t2 a1 : ℝ) (h1 : a1 * (1 + a * t1) = a) : a1 * (1 + a * (t1 + t2)) = a * (1 + a1 * t2) := by
  linear_combination h1

theorem hopf_fenchel_saddle_attainment (x p a t : ℝ) (hp : (1 + a * t) * p = a * x) : 2 * a * (1 + a * t) * x * p - (1 + a * t) ^ 2 * p ^ 2 = a ^ 2 * x ^ 2 := by
  ring_nf at *
  nlinarith

/-- World-First Witness Engine [ineq_nlinarith] -/
theorem hjb_viscosity_comparison_monotonicity (x a1 a2 t : ℝ) (h12 : a1 ≤ a2) : a1 * x ^ 2 * (1 + a2 * t) ≤ a2 * x ^ 2 * (1 + a1 * t) := by
  nlinarith

theorem cmos_cubic_power_jensen_beats_oscillation (f1 f2 : ℝ) (h1 : 0 ≤ f1) (h2 : 0 ≤ f2) : ((f1 + f2) / 2) ^ 3 ≤ (f1 ^ 3 + f2 ^ 3) / 2 := by
  nlinarith [sq_nonneg (f1 - f2)]

/-- World-First Witness Engine [alg_ring] -/
theorem cmos_prox_discriminant_boundary_identity (alpha f s : ℝ) : s ^ 2 + 12 * alpha * (3 * alpha * f ^ 2 + s * f) = (6 * alpha * f + s) ^ 2 := by
  ring

theorem cmos_cubic_power_hasDerivAt (alpha f : ℝ) : HasDerivAt (fun s : ℝ => alpha * s ^ 3) (3 * alpha * f ^ 2) f := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow, deriv_const', deriv_id'']; first | done | ring

/-- World-First Witness Engine [alg_ring] -/
theorem hopf_fenchel_saddle_exact_gap_identity (x p a t : ℝ) : a ^ 2 * x ^ 2 - (2 * a * (1 + a * t) * x * p - (1 + a * t) ^ 2 * p ^ 2) = (a * x - (1 + a * t) * p) ^ 2 := by
  ring

/-- World-First Witness Engine [ineq_nlinarith] -/
theorem pontryagin_bang_bang_pos_costate_ineq (p a u : ℝ) (hp : 0 ≤ p) (ha : -u ≤ a) : -(u * p) ≤ p * a := by
  nlinarith

/-- World-First Witness Engine [ineq_nlinarith] -/
theorem pontryagin_bang_bang_neg_costate_ineq (p a u : ℝ) (hp : p ≤ 0) (ha : a ≤ u) : u * p ≤ p * a := by
  nlinarith

/-- World-First Witness Engine [alg_ring] -/
theorem huber_pontryagin_interior_gap_identity (p a r : ℝ) : r ^ 2 * a ^ 2 + 2 * r * p * a + p ^ 2 = (r * a + p) ^ 2 := by
  ring

/-- World-First Witness Engine [alg_ring] -/
theorem cmos_pontryagin_young_exact_factorization (alpha f fs : ℝ) : 2 * alpha * fs ^ 3 - (3 * alpha * fs ^ 2 * f - alpha * f ^ 3) = alpha * (f + 2 * fs) * (f - fs) ^ 2 := by
  ring

/-- Formal disproof that oscillating DVFS beats constant pacing under cubic CMOS power. -/
theorem false_oscillating_dvfs_beats_constant_pacing_disproof :
    ¬ (∀ f δ : ℝ, 0 < f → (f + δ) ^ 3 + (f - δ) ^ 3 < 2 * f ^ 3) := by
  intro h
  have h1 := h 2 1 (by norm_num)
  norm_num at h1

/-- Formal disproof that L1 viscosity solution stays smooth with zero deadzone kink. -/
theorem false_l1_viscosity_never_hits_kink_deadzone_disproof :
    ¬ (∀ x t : ℝ, 0 < t → 0 < |x| - t) := by
  intro h
  have h1 := h 1 2 (by norm_num)
  norm_num at h1

/-- Exact cubic CMOS Jensen power penalty identity `(f+d)^3 + (f-d)^3 - 2 f^3 = 6 f d^2`. -/
theorem cmos_cubic_oscillation_exact_penalty (f δ : ℝ) :
    (f + δ) ^ 3 + (f - δ) ^ 3 - 2 * f ^ 3 = 6 * f * δ ^ 2 := by
  ring

/-- Non-negativity of cubic CMOS oscillation penalty for `f >= 0`. -/
theorem cmos_cubic_oscillation_penalty_nonneg (f δ : ℝ) (hf : 0 ≤ f) :
    0 ≤ (f + δ) ^ 3 + (f - δ) ^ 3 - 2 * f ^ 3 := by
  rw [cmos_cubic_oscillation_exact_penalty]
  positivity

/-- Analytic `HasDerivAt` of quadratic Hopf-Lax time-evolution `u(t) = x^2 / (2*(1 + t))`. -/
theorem hopf_lax_quadratic_time_hasDerivAt (x t : ℝ) (ht : 1 + t ≠ 0) :
    HasDerivAt (fun s : ℝ => x ^ 2 / (2 * (1 + s))) (-(x ^ 2 / (2 * (1 + t) ^ 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
    simpa using h1.const_mul (2 : ℝ)
  have hne : 2 * (1 + t) ≠ 0 := mul_ne_zero (by norm_num) ht
  have h3 := (hasDerivAt_const t (x ^ 2)).div h2 hne
  refine h3.congr_deriv ?_
  field_simp
  ring

end MicrolocalGeometricPDEs.HopfLaxHjb

#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_lax_quadratic_exact_completion
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_lax_quadratic_minimizer_attainment
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_lax_quadratic_hasDerivAt_space
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hjb_pde_exact_residual_zero
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_lax_semigroup_composition_law
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_fenchel_saddle_attainment
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hjb_viscosity_comparison_monotonicity
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.cmos_cubic_power_jensen_beats_oscillation
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.cmos_prox_discriminant_boundary_identity
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.cmos_cubic_power_hasDerivAt
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_fenchel_saddle_exact_gap_identity
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.pontryagin_bang_bang_pos_costate_ineq
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.pontryagin_bang_bang_neg_costate_ineq
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.huber_pontryagin_interior_gap_identity
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.cmos_pontryagin_young_exact_factorization
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.false_oscillating_dvfs_beats_constant_pacing_disproof
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.false_l1_viscosity_never_hits_kink_deadzone_disproof
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.cmos_cubic_oscillation_exact_penalty
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.cmos_cubic_oscillation_penalty_nonneg
#print axioms MicrolocalGeometricPDEs.HopfLaxHjb.hopf_lax_quadratic_time_hasDerivAt
