import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.KdvHirotaSoliton

theorem kdv_soliton_speed_twice_amplitude (k : ℝ) : 4 * k ^ 2 = 2 * (2 * k ^ 2) := by
  ring

theorem hirota_interaction_coeff_strict_lt_one (k1 k2 : ℝ) (h1 : 0 < k1) (h2 : 0 < k2) : (k1 - k2) ^ 2 < (k1 + k2) ^ 2 := by
  nlinarith

theorem hirota_interaction_coeff_nonneg (k1 k2 : ℝ) : 0 ≤ ((k1 - k2) / (k1 + k2)) ^ 2 := by
  positivity

theorem kdv_two_soliton_mass_additive (k1 k2 : ℝ) : 4 * k1 + 4 * k2 = 4 * (k1 + k2) := by
  ring

theorem kdv_two_soliton_momentum_additive (k1 k2 : ℝ) : (16 / 3 : ℝ) * k1 ^ 3 + (16 / 3) * k2 ^ 3 = (16 / 3) * (k1 ^ 3 + k2 ^ 3) := by
  ring

theorem kdv_phase_shift_momentum_balance (k1 k2 s : ℝ) (h1 : k1 ≠ 0) (h2 : k2 ≠ 0) : k1 * (s / k1) + k2 * (-s / k2) = 0 := by
  field_simp; ring

theorem miura_transform_quadratic_identity (v vx : ℝ) : (v ^ 2 + vx) - (v ^ 2 - vx) = 2 * vx := by
  ring

theorem kdv_l2_energy_nonneg (u : ℝ) : 0 ≤ u ^ 2 / 2 := by
  positivity

theorem kdv_soliton_mass_pos (k : ℝ) (hk : 0 < k) : 0 < 4 * k := by
  aesop

theorem kdv_soliton_speed_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => 4 * x ^ 2) (8 * k) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kdv_hirota_bilinear_diff (f fx fxx : ℝ) : (f * fxx - fx ^ 2) + fx ^ 2 = f * fxx := by
  ring

theorem kdv_faster_soliton_strictly_taller (k1 k2 : ℝ) (h2 : 0 < k2) (h12 : k2 < k1) :
    2 * k2 ^ 2 < 2 * k1 ^ 2 ∧ 4 * k2 ^ 2 < 4 * k1 ^ 2 := by
  constructor <;> nlinarith

theorem kdv_burgers_shock_time_pos : (0 : ℝ) < Real.sqrt 3 / 8 := by positivity

theorem false_kdv_speed_constant_disproof : ¬ (∀ k : ℝ, 4 * k ^ 2 = 4) := by
  intro h; have h1 := h 2; norm_num at h1

end TopologicalNoneqPhysics.KdvHirotaSoliton

#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_soliton_speed_twice_amplitude
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.hirota_interaction_coeff_strict_lt_one
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.hirota_interaction_coeff_nonneg
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_two_soliton_mass_additive
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_two_soliton_momentum_additive
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_phase_shift_momentum_balance
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.miura_transform_quadratic_identity
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_l2_energy_nonneg
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_soliton_mass_pos
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_soliton_speed_hasDerivAt
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_hirota_bilinear_diff
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_faster_soliton_strictly_taller
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.kdv_burgers_shock_time_pos
#print axioms TopologicalNoneqPhysics.KdvHirotaSoliton.false_kdv_speed_constant_disproof
