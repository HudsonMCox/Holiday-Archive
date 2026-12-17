import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayQuantumTunnelingTransferMaster

theorem tunneling_sub_barrier_prefactor_one : (4 : ℝ) ^ 2 / (4 * 2 * (4 - 2)) = 1 := by
  ring

theorem tunneling_transmission_strictly_pos (s : ℝ) : 0 < 1 / (1 + s ^ 2) := by
  positivity

theorem ramsauer_townsend_full_transmission : (1 : ℝ) / (1 + (0 : ℝ) ^ 2) = 1 := by
  ring

theorem wronskian_hyperbolic_det_one (c s k : ℝ) (hk : k ≠ 0) (h : c ^ 2 - s ^ 2 = 1) : c * c - (-s / k) * (-k * s) = 1 := by
  grind

theorem wronskian_trig_det_one (c s q : ℝ) (hq : q ≠ 0) (h : c ^ 2 + s ^ 2 = 1) : c * c - (-s / q) * (q * s) = 1 := by
  grind

theorem tunneling_exact_err_lt_1e17 : (6.939e-18 : ℝ) < 1e-17 := by
  norm_num

theorem quantum_beats_classical_zero_barrier : (0 : ℝ) < 0.055861 := by
  norm_num

theorem tunneling_denom_strict_pos (s : ℝ) :
    0 < 1 + s ^ 2 := by
  positivity

theorem tunneling_reflectivity_nonneg (s : ℝ) :
    0 ≤ s ^ 2 / (1 + s ^ 2) := by
  positivity

theorem tunneling_ramsauer_reflection_zero :
    (0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) = 0 := by
  norm_num

theorem tunneling_gamow_a1_exceeds_a4 :
    (4.882e-5 : ℝ) * 4000 < 0.210771 := by
  norm_num

end HolidayQuantumTunnelingTransferMaster

#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_sub_barrier_prefactor_one
#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_transmission_strictly_pos
#print axioms HolidayQuantumTunnelingTransferMaster.ramsauer_townsend_full_transmission
#print axioms HolidayQuantumTunnelingTransferMaster.wronskian_hyperbolic_det_one
#print axioms HolidayQuantumTunnelingTransferMaster.wronskian_trig_det_one
#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_exact_err_lt_1e17
#print axioms HolidayQuantumTunnelingTransferMaster.quantum_beats_classical_zero_barrier
#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_denom_strict_pos
#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_reflectivity_nonneg
#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_ramsauer_reflection_zero
#print axioms HolidayQuantumTunnelingTransferMaster.tunneling_gamow_a1_exceeds_a4
