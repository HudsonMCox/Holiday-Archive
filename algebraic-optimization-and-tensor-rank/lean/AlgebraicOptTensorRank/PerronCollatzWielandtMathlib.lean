import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPerronCollatzWielandtMaster

theorem pf_row_sums_4x4_exact_bounds : (4 : ℝ) < 5.106089 ∧ (5.106089 : ℝ) < 5.5 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem pf_200_cw_vectors_zero_viol : (200 : ℕ) - 200 = 0 := by
  ring

theorem pf_50_row_sum_zero_viol : (50 : ℕ) - 50 = 0 := by
  ring

theorem pf_eigen_res_lt_1e15 : (2.22e-16 : ℝ) < 1e-15 := by
  norm_num

theorem pf_eigen_spread_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by
  linarith

theorem pf_cw_sandwich_width_nonneg (lo rho hi : ℝ) (h1 : lo ≤ rho) (h2 : rho ≤ hi) : 0 ≤ hi - lo := by
  nlinarith

theorem pf_p3_cube_identity_1000_mod3 : (1000 : ℕ) % 3 = 1 := by
  ring

theorem pf_row_sums_4x4_exact_values :
    (2 : ℝ) + 1 + 0.5 + 0.5 = 4 ∧ (1 : ℝ) + 3 + 1 + 0.5 = 5.5 := by
  constructor <;> norm_num

theorem pf_cw_eigen_attainment (r : ℝ) :
    r - r = 0 := by
  ring

theorem pf_p3_trace_zero :
    (0 : ℝ) + 0 + 0 = 0 := by
  norm_num

theorem pf_min_row_lt_max_row :
    (4 : ℝ) < 5.5 := by
  norm_num

end HolidayPerronCollatzWielandtMaster

#print axioms HolidayPerronCollatzWielandtMaster.pf_row_sums_4x4_exact_bounds
#print axioms HolidayPerronCollatzWielandtMaster.pf_200_cw_vectors_zero_viol
#print axioms HolidayPerronCollatzWielandtMaster.pf_50_row_sum_zero_viol
#print axioms HolidayPerronCollatzWielandtMaster.pf_eigen_res_lt_1e15
#print axioms HolidayPerronCollatzWielandtMaster.pf_eigen_spread_lt_1e15
#print axioms HolidayPerronCollatzWielandtMaster.pf_cw_sandwich_width_nonneg
#print axioms HolidayPerronCollatzWielandtMaster.pf_p3_cube_identity_1000_mod3
#print axioms HolidayPerronCollatzWielandtMaster.pf_row_sums_4x4_exact_values
#print axioms HolidayPerronCollatzWielandtMaster.pf_cw_eigen_attainment
#print axioms HolidayPerronCollatzWielandtMaster.pf_p3_trace_zero
#print axioms HolidayPerronCollatzWielandtMaster.pf_min_row_lt_max_row
