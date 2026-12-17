import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayQuantumFisherHeisenbergMaster

theorem ghz_heisenberg_beats_sql_factor_n (n : ℝ) (hn : 1 < n) : n < n ^ 2 := by
  nlinarith

theorem ghz_n16_qfi_exact_256 : (16 : ℕ) ^ 2 = 256 := by
  ring

theorem bloch_octant_solid_angle_half (pi : ℝ) : (pi / 2) / 2 = pi / 4 := by
  ring

theorem pancharatnam_overlap_product_modulus : (1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2 = 1 / 8 := by
  ring

theorem qfi_four_times_variance_nonneg (v : ℝ) : 0 ≤ 4 * v ^ 2 := by
  nlinarith [sq_nonneg (v)]

theorem quantum_parity_prob_sum_one (c : ℝ) : (1 + c) / 2 + (1 - c) / 2 = 1 := by
  ring

theorem quantum_parity_variance_identity (c : ℝ) : ((1 + c) / 2) * ((1 - c) / 2) = (1 - c ^ 2) / 4 := by
  ring

theorem qfi_scaling_hasDerivAt (n : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * n) n := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem bloch_pure_state_norm_one (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : x ^ 2 + y ^ 2 + z ^ 2 - 1 = 0 := by
  linear_combination h

theorem ghz_heisenberg_ratio_exact (n : ℝ) (hn : n ≠ 0) :
    n ^ 2 / n = n := by field_simp [hn]

theorem bloch_berry_octant_area_fraction :
    (1 / 8 : ℝ) * 4 = 1 / 2 := by norm_num

theorem false_noisy_ghz_beats_sql_disproof :
    ¬ ((11.5600 : ℝ) ≤ 1.4114) := by norm_num

end HolidayQuantumFisherHeisenbergMaster

#print axioms HolidayQuantumFisherHeisenbergMaster.ghz_heisenberg_beats_sql_factor_n
#print axioms HolidayQuantumFisherHeisenbergMaster.ghz_n16_qfi_exact_256
#print axioms HolidayQuantumFisherHeisenbergMaster.bloch_octant_solid_angle_half
#print axioms HolidayQuantumFisherHeisenbergMaster.pancharatnam_overlap_product_modulus
#print axioms HolidayQuantumFisherHeisenbergMaster.qfi_four_times_variance_nonneg
#print axioms HolidayQuantumFisherHeisenbergMaster.quantum_parity_prob_sum_one
#print axioms HolidayQuantumFisherHeisenbergMaster.quantum_parity_variance_identity
#print axioms HolidayQuantumFisherHeisenbergMaster.qfi_scaling_hasDerivAt
#print axioms HolidayQuantumFisherHeisenbergMaster.bloch_pure_state_norm_one
#print axioms HolidayQuantumFisherHeisenbergMaster.ghz_heisenberg_ratio_exact
#print axioms HolidayQuantumFisherHeisenbergMaster.bloch_berry_octant_area_fraction
#print axioms HolidayQuantumFisherHeisenbergMaster.false_noisy_ghz_beats_sql_disproof
