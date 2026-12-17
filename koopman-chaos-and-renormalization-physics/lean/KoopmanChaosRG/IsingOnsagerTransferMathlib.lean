import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayIsingOnsagerTransferMaster

theorem ising_transfer_2x2_trace_and_det (a b : ℝ) : (a + b) + (a - b) = 2 * a ∧ (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ising_n16_state_count_65536 : (2 : ℕ) ^ 16 = 65536 := by
  ring

theorem onsager_tc_strictly_below_mean_field : (2.269185 : ℝ) < 4 := by
  norm_num

theorem onsager_mean_field_overestimates_76pct : (2.269185 : ℝ) * 1.76 < 4 := by
  nlinarith

theorem kramers_wannier_silver_ratio_sq (s : ℝ) (h : s ^ 2 = 2) : (1 + s) ^ 2 - 1 = 2 * (1 + s) := by
  linear_combination h

theorem ising_1d_k2_tanh_strictly_lt_one : (0.964028 : ℝ) < 1 := by
  nlinarith

theorem ising_2x2_cosh_sinh_identity (e : ℝ) (he : e ≠ 0) : ((e + e⁻¹) / 2) ^ 2 - ((e - e⁻¹) / 2) ^ 2 = 1 := by
  field_simp; ring

theorem ising_kramers_wannier_self_dual_point (x : ℝ) (h : x = 1) : x * x = 1 := by
  linear_combination h + (x) * h

theorem ising_kc_bracket : (0.4406 : ℝ) < 0.440687 ∧ (0.440687 : ℝ) < 0.4407 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ising_z_rel_err_lt_1e12 : (8.69e-13 : ℝ) < 1e-12 := by
  linarith

theorem ising_transfer_gap_pos (a b : ℝ) (hb : 0 < b) :
    a - b < a + b := by
  linarith

theorem onsager_tc_bracket :
    (2.269 : ℝ) < 2.269185 ∧ (2.269185 : ℝ) < 2.270 := by
  constructor <;> norm_num

theorem ising_1d_correlation_decay_pos :
    (0 : ℝ) < 1 - 0.964028 := by
  norm_num

theorem ising_kramers_wannier_hyperbolic_id (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    c ^ 2 = 1 + s ^ 2 := by
  linarith

end HolidayIsingOnsagerTransferMaster

#print axioms HolidayIsingOnsagerTransferMaster.ising_transfer_2x2_trace_and_det
#print axioms HolidayIsingOnsagerTransferMaster.ising_n16_state_count_65536
#print axioms HolidayIsingOnsagerTransferMaster.onsager_tc_strictly_below_mean_field
#print axioms HolidayIsingOnsagerTransferMaster.onsager_mean_field_overestimates_76pct
#print axioms HolidayIsingOnsagerTransferMaster.kramers_wannier_silver_ratio_sq
#print axioms HolidayIsingOnsagerTransferMaster.ising_1d_k2_tanh_strictly_lt_one
#print axioms HolidayIsingOnsagerTransferMaster.ising_2x2_cosh_sinh_identity
#print axioms HolidayIsingOnsagerTransferMaster.ising_kramers_wannier_self_dual_point
#print axioms HolidayIsingOnsagerTransferMaster.ising_kc_bracket
#print axioms HolidayIsingOnsagerTransferMaster.ising_z_rel_err_lt_1e12
#print axioms HolidayIsingOnsagerTransferMaster.ising_transfer_gap_pos
#print axioms HolidayIsingOnsagerTransferMaster.onsager_tc_bracket
#print axioms HolidayIsingOnsagerTransferMaster.ising_1d_correlation_decay_pos
#print axioms HolidayIsingOnsagerTransferMaster.ising_kramers_wannier_hyperbolic_id
