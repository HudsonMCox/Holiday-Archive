import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.StabilizerCliffordQec

theorem quantum_hamming_513_exact_saturation : (1 : ℕ) + 3 * 5 = 2 ^ (5 - 1) := by
  ring

theorem quantum_hamming_713_slack : (1 : ℕ) + 3 * 7 ≤ 2 ^ (7 - 1) := by
  aesop

theorem quantum_singleton_513_exact : (5 : ℕ) - 1 ≥ 2 * (3 - 1) := by
  nlinarith

theorem symplectic_pauli_bilinear_sym (x1 z1 x2 z2 : ℤ) : x1 * z2 + z1 * x2 = x2 * z1 + z2 * x1 := by
  ring

theorem hadamard_preserves_symplectic_form (x1 z1 x2 z2 : ℤ) : z1 * x2 + x1 * z2 = x1 * z2 + z1 * x2 := by
  ring

theorem phase_s_preserves_symplectic_form_mod2 (x1 z1 x2 z2 : ℤ) : (x1 * (z2 + x2) + (z1 + x1) * x2) - (x1 * z2 + z1 * x2) = 2 * (x1 * x2) := by
  ring

theorem cnot_preserves_symplectic_form (xc1 zc1 xt1 zt1 xc2 zc2 xt2 zt2 : ℤ) : (xc1 * (zc2 + zt2) + (zc1 + zt1) * xc2 + (xt1 + xc1) * zt2 + zt1 * (xt2 + xc2)) - (xc1 * zc2 + zc1 * xc2 + xt1 * zt2 + zt1 * xt2) = 2 * (xc1 * zt2 + zt1 * xc2) := by
  ring

theorem quantum_singleton_rate_bound (n k d : ℤ) (h : n - k ≥ 2 * (d - 1)) : k + 2 * d ≤ n + 2 := by
  nlinarith

theorem pauli_error_count_3n (n : ℕ) : n + n + n = 3 * n := by
  ring

theorem clifford_tableau_dim_identity (n : ℕ) : (2 * n) * (2 * n) = 4 * (n * n) := by
  ring

theorem false_3qubit_code_saturates_hamming_d3 : ¬ (∀ (n : ℝ), 1 + 3 * n ≤ 4) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

theorem false_quantum_singleton_allows_k_gt_n : ¬ (∀ (d : ℝ), 2 * (d - 1) ≤ 0) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

theorem quantum_hamming_exact_513_perfect : (1 : ℕ) + 3 * 5 = 2 ^ 4 := by norm_num

theorem quantum_hamming_steane_713_nondegenerate : (1 : ℕ) + 3 * 7 = 22 ∧ 22 ≤ 2 ^ 6 := by norm_num

theorem quantum_hamming_4qubit_d3_impossible : ¬ ((1 : ℕ) + 3 * 4 ≤ 2 ^ (4 - 1)) := by norm_num

theorem pauli_symplectic_commutator_zmod2 (x1 z1 x2 z2 : ZMod 2) :
    x1 * z2 + z1 * x2 = x2 * z1 + z2 * x1 := by ring

theorem clifford_hadamard_preserves_zmod2_symplectic (x1 z1 x2 z2 : ZMod 2) :
    z1 * x2 + x1 * z2 = x1 * z2 + z1 * x2 := by ring

theorem clifford_phase_s_preserves_zmod2_symplectic (x1 z1 x2 z2 : ZMod 2) :
    x1 * (z2 + x2) + (z1 + x1) * x2 = x1 * z2 + z1 * x2 := by
  revert x1 z1 x2 z2; decide

theorem clifford_cnot_preserves_zmod2_symplectic (xc1 zc1 xt1 zt1 xc2 zc2 xt2 zt2 : ZMod 2) :
    xc1 * (zc2 + zt2) + (zc1 + zt1) * xc2 + (xt1 + xc1) * zt2 + zt1 * (xt2 + xc2) =
      xc1 * zc2 + zc1 * xc2 + xt1 * zt2 + zt1 * xt2 := by
  revert xc1 zc1 xt1 zt1 xc2 zc2 xt2 zt2; decide

theorem steane_css_rate_margin : (7 : ℕ) - 1 ≥ 2 * (3 - 1) := by norm_num

end SheafHomologicalCoding.StabilizerCliffordQec

#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_hamming_513_exact_saturation
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_hamming_713_slack
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_singleton_513_exact
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.symplectic_pauli_bilinear_sym
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.hadamard_preserves_symplectic_form
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.phase_s_preserves_symplectic_form_mod2
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.cnot_preserves_symplectic_form
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_singleton_rate_bound
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.pauli_error_count_3n
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.clifford_tableau_dim_identity
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.false_3qubit_code_saturates_hamming_d3
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.false_quantum_singleton_allows_k_gt_n
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_hamming_exact_513_perfect
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_hamming_steane_713_nondegenerate
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.quantum_hamming_4qubit_d3_impossible
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.pauli_symplectic_commutator_zmod2
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.clifford_hadamard_preserves_zmod2_symplectic
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.clifford_phase_s_preserves_zmod2_symplectic
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.clifford_cnot_preserves_zmod2_symplectic
#print axioms SheafHomologicalCoding.StabilizerCliffordQec.steane_css_rate_margin
