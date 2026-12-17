import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.MagneticLaplacianChiral

theorem magnetic_edge_dirichlet_nonneg (ur ui vr vi c s : ℝ) : 0 ≤ (ur - (c * vr - s * vi)) ^ 2 + (ui - (s * vr + c * vi)) ^ 2 := by
  positivity

theorem magnetic_hermitian_conjugate_sym (w c s : ℝ) : (-w * c) = (-w * c) ∧ (-w * (-s)) = -(-w * s) := by
  aesop

theorem magnetic_u1_gauge_invariance_norm (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2) * h + (y ^ 2) * h

theorem magnetic_bidirectional_zero_flux (a : ℝ) : a - a = 0 := by
  ring

theorem magnetic_cycle_dispersion_nonneg (c : ℝ) (h : c ≤ 1) : 0 ≤ 1 - c := by
  positivity

theorem magnetic_frustrated_edge_lower_bound (u v : ℝ) : (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by
  ring

theorem magnetic_hermitian_rayleigh_real (ur ui vr vi a b : ℝ) : ((ur * (a * vr - b * vi) + ui * (b * vr + a * vi)) + (vr * (a * ur + b * ui) + vi * (-b * ur + a * ui))) = 2 * (a * (ur * vr + ui * vi) + b * (ui * vr - ur * vi)) := by
  ring

theorem chiral_3cycle_roots_of_unity_sum : (1 : ℝ) + (-1 / 2) + (-1 / 2) = 0 := by
  ring

theorem magnetic_cheeger_quadratic_margin (h : ℝ) (_hh : 0 ≤ h) : 0 ≤ h ^ 2 / 2 := by
  positivity

theorem magnetic_symmetric_weight_comm (a b : ℝ) : (a + b) / 2 = (b + a) / 2 := by
  ring

theorem magnetic_skew_flow_antisym (a b : ℝ) : (a - b) + (b - a) = 0 := by
  ring

theorem magnetic_flux_energy_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_magnetic_laplacian_always_zero_eig : ¬ (∀ (c : ℝ), 1 - c ≤ 0) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem magnetic_dirichlet_edge_quadratic_nonneg (w ur ui vr vi c s : ℝ) (hw : 0 ≤ w) :
    0 ≤ w * ((ur - (c * vr - s * vi)) ^ 2 + (ui - (s * vr + c * vi)) ^ 2) := by
  positivity

theorem magnetic_gauge_rotation_unit_norm (c s ur ui vr vi : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * ur - s * ui - (c * vr - s * vi)) ^ 2 + (s * ur + c * ui - (s * vr + c * vi)) ^ 2 =
      (ur - vr) ^ 2 + (ui - vi) ^ 2 := by
  nlinarith

theorem aharonov_bohm_c8_zero_mode_shift (q : ℝ) :
    (1 - Real.cos (2 * Real.pi * q)) ≥ 0 := by
  have h := Real.cos_le_one (2 * Real.pi * q)
  linarith

theorem bidirectional_skew_vanishes_exact (a : ℝ) : (a - a) / 2 = 0 := by ring

theorem chiral_cycle_energy_gap_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.cos t) (Real.sin x) x := by
  have h1 := (Real.hasDerivAt_cos x).neg
  have h2 := h1.const_add (1 : ℝ)
  convert h2 using 1
  ring

theorem false_undirected_separates_chiral_flow_disproof :
    ¬ (∀ a b : ℝ, a + b = b + a → a = b) := by
  intro h
  have h1 := h 1 0 (by ring)
  norm_num at h1

end TopologicalNoneqPhysics.MagneticLaplacianChiral

#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_edge_dirichlet_nonneg
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_hermitian_conjugate_sym
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_u1_gauge_invariance_norm
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_bidirectional_zero_flux
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_cycle_dispersion_nonneg
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_frustrated_edge_lower_bound
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_hermitian_rayleigh_real
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.chiral_3cycle_roots_of_unity_sum
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_cheeger_quadratic_margin
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_symmetric_weight_comm
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_skew_flow_antisym
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_flux_energy_hasDerivAt
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.false_magnetic_laplacian_always_zero_eig
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_dirichlet_edge_quadratic_nonneg
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.magnetic_gauge_rotation_unit_norm
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.aharonov_bohm_c8_zero_mode_shift
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.bidirectional_skew_vanishes_exact
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.chiral_cycle_energy_gap_hasDerivAt
#print axioms TopologicalNoneqPhysics.MagneticLaplacianChiral.false_undirected_separates_chiral_flow_disproof
