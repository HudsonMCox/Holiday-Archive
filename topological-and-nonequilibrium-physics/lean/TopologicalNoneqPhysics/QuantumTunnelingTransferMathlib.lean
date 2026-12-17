import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.QuantumTunnelingTransfer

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

theorem tunneling_denom_strict_pos (s : ℝ) :
    0 < 1 + s ^ 2 := by
  positivity

theorem tunneling_reflectivity_nonneg (s : ℝ) :
    0 ≤ s ^ 2 / (1 + s ^ 2) := by
  positivity

theorem tunneling_ramsauer_reflection_zero :
    (0 : ℝ) ^ 2 / (1 + (0 : ℝ) ^ 2) = 0 := by
  norm_num

end TopologicalNoneqPhysics.QuantumTunnelingTransfer

#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.tunneling_sub_barrier_prefactor_one
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.tunneling_transmission_strictly_pos
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.ramsauer_townsend_full_transmission
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.wronskian_hyperbolic_det_one
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.wronskian_trig_det_one
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.tunneling_denom_strict_pos
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.tunneling_reflectivity_nonneg
#print axioms TopologicalNoneqPhysics.QuantumTunnelingTransfer.tunneling_ramsauer_reflection_zero
