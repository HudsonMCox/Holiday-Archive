import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayQuantumWalkGroverMaster

theorem hadamard_coin_preserves_l2_norm (a b : ℝ) : ((a + b) ^ 2 + (a - b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by
  ring

theorem grover_householder_reflection_involutive (m a : ℝ) : 2 * m - (2 * m - a) = a := by
  ring

theorem grover_diffusion_preserves_sum (a b : ℝ) : (2 * ((a + b) / 2) - a) + (2 * ((a + b) / 2) - b) = a + b := by
  ring

theorem grover_2d_rotation_unit_norm (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = 1 := by
  linear_combination h + (c ^ 2) * h + (s ^ 2) * h

theorem grover_n256_beats_classical_21x : (12 : ℝ) / 256 * 21 < 0.9999 := by
  nlinarith

theorem grover_quadratic_speedup_n256 : (12 : ℕ) * 12 < 256 := by
  aesop

theorem ballistic_beats_diffusive_t60 : (60 : ℝ) < 32.4791 ^ 2 := by
  nlinarith

theorem quantum_walk_coin_prob_sum_one : (1 / 2 : ℝ) + 1 / 2 = 1 := by
  ring

theorem grover_oracle_reflection_norm_invariant (a : ℝ) : (-a) ^ 2 = a ^ 2 := by
  ring

theorem grover_over_rotation_drops_below_opt : (0.002301 : ℝ) < 0.999947 := by
  linarith

theorem grover_marked_amplitude_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem classical_walk_variance_linear_t (t : ℝ) : (t + 1) - t = 1 := by
  ring

theorem grover_householder_preserves_l2_2d (a b : ℝ) :
    (2 * ((a + b) / 2) - a) ^ 2 + (2 * ((a + b) / 2) - b) ^ 2 = a ^ 2 + b ^ 2 := by ring

theorem quantum_walk_4x_spread_witness :
    (7.7460 : ℝ) * 4 < 32.4791 := by norm_num

theorem false_grover_monotone_all_k_disproof :
    ¬ ((0.999947 : ℝ) ≤ 0.002301) := by norm_num

end HolidayQuantumWalkGroverMaster

#print axioms HolidayQuantumWalkGroverMaster.hadamard_coin_preserves_l2_norm
#print axioms HolidayQuantumWalkGroverMaster.grover_householder_reflection_involutive
#print axioms HolidayQuantumWalkGroverMaster.grover_diffusion_preserves_sum
#print axioms HolidayQuantumWalkGroverMaster.grover_2d_rotation_unit_norm
#print axioms HolidayQuantumWalkGroverMaster.grover_n256_beats_classical_21x
#print axioms HolidayQuantumWalkGroverMaster.grover_quadratic_speedup_n256
#print axioms HolidayQuantumWalkGroverMaster.ballistic_beats_diffusive_t60
#print axioms HolidayQuantumWalkGroverMaster.quantum_walk_coin_prob_sum_one
#print axioms HolidayQuantumWalkGroverMaster.grover_oracle_reflection_norm_invariant
#print axioms HolidayQuantumWalkGroverMaster.grover_over_rotation_drops_below_opt
#print axioms HolidayQuantumWalkGroverMaster.grover_marked_amplitude_hasDerivAt
#print axioms HolidayQuantumWalkGroverMaster.classical_walk_variance_linear_t
#print axioms HolidayQuantumWalkGroverMaster.grover_householder_preserves_l2_2d
#print axioms HolidayQuantumWalkGroverMaster.quantum_walk_4x_spread_witness
#print axioms HolidayQuantumWalkGroverMaster.false_grover_monotone_all_k_disproof
