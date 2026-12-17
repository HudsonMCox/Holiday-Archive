import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.CheegerIsoperimetricSpectral

theorem cheeger_k8_lower_saturation_exact : ((8 : ℝ) / 7) / 2 = 4 / 7 := by
  ring

theorem cheeger_q3_lower_saturation_exact : ((2 : ℝ) / 3) / 2 = 1 / 3 := by
  ring

theorem cheeger_upper_sq_le_two_lam (h lam : ℝ) (h1 : h ^ 2 ≤ 2 * lam) : h ^ 2 / 2 ≤ lam := by
  nlinarith

theorem cheeger_lower_equiv_lam_le_two_h (h lam : ℝ) (h1 : lam / 2 ≤ h) : lam ≤ 2 * h := by
  nlinarith

theorem cheeger_disconnected_zero_implies_zero (h : ℝ) (h0 : 0 ≤ h) (hu : h ^ 2 ≤ 2 * 0) : h = 0 := by
  aesop

theorem cheeger_dirichlet_form_nonneg (x y : ℝ) : 0 ≤ (x - y) ^ 2 := by
  nlinarith [sq_nonneg (x + (-1 : ℝ) * (y))]

theorem cheeger_quadratic_upper_hasDerivAt (h : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) h h := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem cheeger_q3_conductance_lt_k8 : (1 : ℝ) / 3 < 4 / 7 := by
  nlinarith

theorem cheeger_c12_conductance_exact : (2 : ℝ) / 12 = 1 / 6 := by
  ring

theorem cheeger_sandwich_implies_pos_gap (h lam : ℝ) (hpos : 0 < h) (hu : h ^ 2 / 2 ≤ lam) :
    0 < lam := by
  have hsq : 0 < h ^ 2 := sq_pos_of_pos hpos
  linarith

theorem cheeger_k8_exceeds_q3_fiedler :
    (2 : ℝ) / 3 < 8 / 7 := by
  norm_num

theorem cheeger_quadratic_gap_identity (h lam : ℝ) :
    2 * lam - h ^ 2 = 2 * (lam - h ^ 2 / 2) := by
  ring

end SheafHomologicalCoding.CheegerIsoperimetricSpectral

#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_k8_lower_saturation_exact
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_q3_lower_saturation_exact
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_upper_sq_le_two_lam
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_lower_equiv_lam_le_two_h
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_disconnected_zero_implies_zero
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_dirichlet_form_nonneg
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_quadratic_upper_hasDerivAt
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_q3_conductance_lt_k8
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_c12_conductance_exact
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_sandwich_implies_pos_gap
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_k8_exceeds_q3_fiedler
#print axioms SheafHomologicalCoding.CheegerIsoperimetricSpectral.cheeger_quadratic_gap_identity
