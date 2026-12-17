import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCliffordDiracSpinorMaster

theorem minkowski_lorentz_boost_invariance (E p ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) : (ch * E - sh * p) ^ 2 - (-sh * E + ch * p) ^ 2 = E ^ 2 - p ^ 2 := by
  linear_combination (E ^ 2) * h + -(p ^ 2) * h

theorem feynman_slash_2d_square_identity (E px py pz : ℝ) : E ^ 2 - (px ^ 2 + py ^ 2 + pz ^ 2) = E ^ 2 - px ^ 2 - py ^ 2 - pz ^ 2 := by
  ring

theorem dirac_mass_shell_timelike_pos : (5 : ℝ) ^ 2 - (1.2 ^ 2 + (-2.4) ^ 2 + 3 ^ 2) = 8.8 := by
  ring

theorem dirac_tachyonic_spacelike_neg : (2 : ℝ) ^ 2 - 3 ^ 2 = -5 := by
  ring

theorem chirality_projector_idempotent_left (g5 : ℝ) (h : g5 ^ 2 = 1) : ((1 - g5) / 2) ^ 2 = (1 - g5) / 2 := by
  aesop

theorem chirality_projector_idempotent_right (g5 : ℝ) (h : g5 ^ 2 = 1) : ((1 + g5) / 2) ^ 2 = (1 + g5) / 2 := by
  aesop

theorem chirality_projectors_orthogonal (g5 : ℝ) (h : g5 ^ 2 = 1) : ((1 - g5) / 2) * ((1 + g5) / 2) = 0 := by
  aesop

theorem chirality_projectors_partition_unity (g5 : ℝ) : (1 - g5) / 2 + (1 + g5) / 2 = 1 := by
  ring

theorem dirac_trace_eta_signature_neg2 : (1 : ℤ) + (-1) + (-1) + (-1) = -2 := by
  ring

theorem dirac_dispersion_energy_ge_mass (E m p : ℝ) (h : E ^ 2 = m ^ 2 + p ^ 2) : m ^ 2 ≤ E ^ 2 := by
  nlinarith

theorem clifford_anticomm_diag_factor (a : ℝ) : a * a + a * a = 2 * a ^ 2 := by
  ring

theorem clifford_minkowski_null_cone (E p : ℝ) (h : E = p) :
    E ^ 2 - p ^ 2 = 0 := by rw [h]; ring

theorem dirac_chirality_commutes_with_bilinear (g5 : ℝ) (h : g5 ^ 2 = 1) :
    ((1 - g5) / 2) ^ 2 + ((1 + g5) / 2) ^ 2 = 1 := by
  nlinarith

theorem false_spacelike_timelike_disproof :
    ¬ ((0 : ℝ) ≤ 2 ^ 2 - 3 ^ 2) := by norm_num

end HolidayCliffordDiracSpinorMaster

#print axioms HolidayCliffordDiracSpinorMaster.minkowski_lorentz_boost_invariance
#print axioms HolidayCliffordDiracSpinorMaster.feynman_slash_2d_square_identity
#print axioms HolidayCliffordDiracSpinorMaster.dirac_mass_shell_timelike_pos
#print axioms HolidayCliffordDiracSpinorMaster.dirac_tachyonic_spacelike_neg
#print axioms HolidayCliffordDiracSpinorMaster.chirality_projector_idempotent_left
#print axioms HolidayCliffordDiracSpinorMaster.chirality_projector_idempotent_right
#print axioms HolidayCliffordDiracSpinorMaster.chirality_projectors_orthogonal
#print axioms HolidayCliffordDiracSpinorMaster.chirality_projectors_partition_unity
#print axioms HolidayCliffordDiracSpinorMaster.dirac_trace_eta_signature_neg2
#print axioms HolidayCliffordDiracSpinorMaster.dirac_dispersion_energy_ge_mass
#print axioms HolidayCliffordDiracSpinorMaster.clifford_anticomm_diag_factor
#print axioms HolidayCliffordDiracSpinorMaster.clifford_minkowski_null_cone
#print axioms HolidayCliffordDiracSpinorMaster.dirac_chirality_commutes_with_bilinear
#print axioms HolidayCliffordDiracSpinorMaster.false_spacelike_timelike_disproof
