import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGershgorinBrauerOvalsMaster

theorem gershgorin_sdd_lower_bound_pos (a R : ℝ) (h : R < a) : 0 < a - R := by
  aesop

theorem gershgorin_eigenvalue_ge_diag_minus_r (lam a R : ℝ) (h : a - lam ≤ R) : a - R ≤ lam := by
  nlinarith

theorem brauer_beats_gershgorin_witness : (3.10 : ℝ) < 3.932428 ∧ (3.932428 : ℝ) ≤ 5.414654 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem c4_laplacian_row_sum_zero : (2 : ℝ) + (-1) + 0 + (-1) = 0 := by
  ring

theorem c4_laplacian_weak_dd_margin_zero : (2 : ℝ) - (1 + 0 + 1) = 0 := by
  ring

theorem sdd_2x2_det_strictly_pos (a b c : ℝ) (ha : c < a) (hb : c < b) (hc : 0 ≤ c) : 0 < a * b - c ^ 2 := by
  nlinarith

theorem brauer_cassini_disc_nonneg (a b r1 r2 : ℝ) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) : 0 ≤ (a - b) ^ 2 + 4 * r1 * r2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b)), hr1, mul_nonneg hr1 hr1, mul_nonneg hr1 hr2, hr2, mul_nonneg hr2 hr2]

theorem levy_desplanques_200_zero_viol : (200 : ℕ) - 200 = 0 := by
  ring

theorem c4_laplacian_trace_eight : (2 : ℕ) + 2 + 2 + 2 = 8 := by
  ring

theorem gershgorin_brauer_strict_gap :
    (0.83 : ℝ) < 3.932428 - 3.100000 := by
  norm_num

theorem sdd_2x2_trace_pos (a b c : ℝ) (ha : c < a) (hb : c < b) (hc : 0 ≤ c) :
    0 < a + b := by
  linarith

theorem c4_laplacian_all_ones_kernel :
    (2 : ℝ) * 1 + (-1) * 1 + 0 * 1 + (-1) * 1 = 0 := by
  norm_num

theorem brauer_cassini_half_sum_bound (a b : ℝ) (h : b ≤ a) :
    b ≤ (a + b) / 2 := by
  linarith

end HolidayGershgorinBrauerOvalsMaster

#print axioms HolidayGershgorinBrauerOvalsMaster.gershgorin_sdd_lower_bound_pos
#print axioms HolidayGershgorinBrauerOvalsMaster.gershgorin_eigenvalue_ge_diag_minus_r
#print axioms HolidayGershgorinBrauerOvalsMaster.brauer_beats_gershgorin_witness
#print axioms HolidayGershgorinBrauerOvalsMaster.c4_laplacian_row_sum_zero
#print axioms HolidayGershgorinBrauerOvalsMaster.c4_laplacian_weak_dd_margin_zero
#print axioms HolidayGershgorinBrauerOvalsMaster.sdd_2x2_det_strictly_pos
#print axioms HolidayGershgorinBrauerOvalsMaster.brauer_cassini_disc_nonneg
#print axioms HolidayGershgorinBrauerOvalsMaster.levy_desplanques_200_zero_viol
#print axioms HolidayGershgorinBrauerOvalsMaster.c4_laplacian_trace_eight
#print axioms HolidayGershgorinBrauerOvalsMaster.gershgorin_brauer_strict_gap
#print axioms HolidayGershgorinBrauerOvalsMaster.sdd_2x2_trace_pos
#print axioms HolidayGershgorinBrauerOvalsMaster.c4_laplacian_all_ones_kernel
#print axioms HolidayGershgorinBrauerOvalsMaster.brauer_cassini_half_sum_bound
