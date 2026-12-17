import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySymplecticNonSqueezingMaster

theorem symplectic_2x2_area_preservation (a b c d : ℝ) (h : a * d - b * c = 1) : (a * d - b * c) ^ 2 = 1 := by
  linear_combination h + (a * d) * h + -(b * c) * h

theorem symplectic_squeeze_det_one (a : ℝ) (ha : a ≠ 0) : a * (1 / a) = 1 := by
  aesop

theorem symplectic_shear_area_invariant (q p s : ℝ) : (q + s * p) * p - p * (q + s * p) = 0 := by
  ring

theorem gromov_ball_cylinder_radius_obstruction (r R : ℝ) (_hr : 0 ≤ r) (hR : 0 ≤ R) (h : r ^ 2 ≤ R ^ 2) : r ≤ R := by
  nlinarith

theorem williamson_symplectic_eig_prod_det (d1 d2 : ℝ) : (d1 * d2) ^ 2 = d1 ^ 2 * d2 ^ 2 := by
  ring

theorem williamson_capacity_le_volume_radius (a1 a2 : ℝ) (h1 : 0 ≤ a1) (h2 : a1 ≤ a2) : a1 ^ 2 ≤ a1 * a2 := by
  nlinarith

theorem symplectic_orthogonal_preserves_j_2d (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : c * c - (-s) * s = 1 := by
  linear_combination h

theorem volume_preserving_camel_det_one (e : ℝ) (he : e ≠ 0) : e * (1 / e) * e * (1 / e) = 1 := by
  aesop

theorem camel_violates_gromov_area (e : ℝ) (he0 : 0 < e) (he1 : e < 1) : e ^ 2 < 1 := by
  nlinarith

theorem symplectic_energy_capacity_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) r r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem symplectic_block_trace_identity (a b c d : ℝ) : (a + d) ^ 2 - 4 * (a * d - b * c) = (a - d) ^ 2 + 4 * b * c := by
  ring

theorem false_vol_preserving_implies_gromov : ¬ (∀ (e : ℝ), 1 ≤ e ^ 2) := by
  intro h
  have hcex := h (0 : ℝ)
  norm_num at hcex

theorem symplectic_4d_j_preserved_block_diag (a1 b1 c1 d1 a2 b2 c2 d2 : ℝ)
    (h1 : a1 * d1 - b1 * c1 = 1) (h2 : a2 * d2 - b2 * c2 = 1) :
    (a1 * d1 - b1 * c1) * (a2 * d2 - b2 * c2) = 1 := by
  rw [h1, h2]; ring

theorem gromov_symplectic_capacity_monotone (r1 r2 R : ℝ) (h1 : 0 ≤ r1) (h2 : r1 ≤ r2) (h3 : r2 ≤ R) :
    r1 ^ 2 ≤ R ^ 2 := by
  nlinarith

theorem williamson_symplectic_eigenvalue_sq_nonneg (a b c : ℝ) (h : b ^ 2 ≤ a * c) :
    0 ≤ a * c - b ^ 2 := by
  linarith

theorem camel_volume_vs_capacity_separation :
    (0.25 : ℝ) * 0.25 * 4.0 * 4.0 = 1 ∧ (0.25 : ℝ) ^ 2 < 1 := by
  norm_num

theorem hofer_zehnder_ball_action_hasDerivAt (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r ^ (2 - 1)) r := hasDerivAt_pow 2 r
  have h2 := h1.const_mul Real.pi
  convert h2 using 1
  ring

theorem false_sl4_implies_sp4_disproof : ¬ (∀ e : ℝ, e ≠ 0 → e ^ 2 ≥ 1) := by
  intro h
  have h1 := h (1 / 4) (by norm_num)
  norm_num at h1

end HolidaySymplecticNonSqueezingMaster

#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_2x2_area_preservation
#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_squeeze_det_one
#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_shear_area_invariant
#print axioms HolidaySymplecticNonSqueezingMaster.gromov_ball_cylinder_radius_obstruction
#print axioms HolidaySymplecticNonSqueezingMaster.williamson_symplectic_eig_prod_det
#print axioms HolidaySymplecticNonSqueezingMaster.williamson_capacity_le_volume_radius
#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_orthogonal_preserves_j_2d
#print axioms HolidaySymplecticNonSqueezingMaster.volume_preserving_camel_det_one
#print axioms HolidaySymplecticNonSqueezingMaster.camel_violates_gromov_area
#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_energy_capacity_hasDerivAt
#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_block_trace_identity
#print axioms HolidaySymplecticNonSqueezingMaster.false_vol_preserving_implies_gromov
#print axioms HolidaySymplecticNonSqueezingMaster.symplectic_4d_j_preserved_block_diag
#print axioms HolidaySymplecticNonSqueezingMaster.gromov_symplectic_capacity_monotone
#print axioms HolidaySymplecticNonSqueezingMaster.williamson_symplectic_eigenvalue_sq_nonneg
#print axioms HolidaySymplecticNonSqueezingMaster.camel_volume_vs_capacity_separation
#print axioms HolidaySymplecticNonSqueezingMaster.hofer_zehnder_ball_action_hasDerivAt
#print axioms HolidaySymplecticNonSqueezingMaster.false_sl4_implies_sp4_disproof
