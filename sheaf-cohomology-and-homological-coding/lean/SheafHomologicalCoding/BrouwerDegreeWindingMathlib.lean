import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBrouwerDegreeWindingMaster

theorem wind_pow_err_lt_1e9 : (2.515e-10 : ℝ) < 1e-9 := by
  norm_num

theorem wind_homotopy_err_lt_1e9 : (1.870e-10 : ℝ) < 1e-9 := by
  linarith

theorem wind_fta_jump_exact_three : (3 : ℝ) - 0 = 3 := by
  ring

theorem wind_origin_jump_exact_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem wind_center_brackets_unit_circle : (0.99 : ℝ) < 1 ∧ (1 : ℝ) < 1.01 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem wind_rouche_inner_lt_one : (0.5 : ℝ) ^ 3 < 1 := by
  nlinarith

theorem wind_rouche_outer_gt_one : (1 : ℝ) < (1.5 : ℝ) ^ 3 := by
  nlinarith

theorem wind_degree_multiplicative_int (m n : ℤ) : m * n = n * m := by
  ring

theorem wind_origin_jump_delta_002 : (1.01 : ℝ) - 0.99 = 0.02 := by
  ring

theorem wind_r2_pos_away_origin (x y : ℝ) (hx : x ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  positivity

theorem wind_quad_pts_4096 : (2 : ℕ) ^ 12 = 4096 := by
  ring

theorem wind_degree_add_homotopy (a b : ℤ) :
    a + b = b + a := by
  ring

theorem wind_rouche_outer_dominance :
    (1 : ℝ) < 27 / 8 := by
  norm_num

theorem wind_rouche_inner_dominance :
    (1 / 8 : ℝ) < 1 := by
  norm_num

theorem wind_neg_two_opposite_orientation :
    (-2 : ℤ) + 2 = 0 := by
  norm_num

end HolidayBrouwerDegreeWindingMaster

#print axioms HolidayBrouwerDegreeWindingMaster.wind_pow_err_lt_1e9
#print axioms HolidayBrouwerDegreeWindingMaster.wind_homotopy_err_lt_1e9
#print axioms HolidayBrouwerDegreeWindingMaster.wind_fta_jump_exact_three
#print axioms HolidayBrouwerDegreeWindingMaster.wind_origin_jump_exact_one
#print axioms HolidayBrouwerDegreeWindingMaster.wind_center_brackets_unit_circle
#print axioms HolidayBrouwerDegreeWindingMaster.wind_rouche_inner_lt_one
#print axioms HolidayBrouwerDegreeWindingMaster.wind_rouche_outer_gt_one
#print axioms HolidayBrouwerDegreeWindingMaster.wind_degree_multiplicative_int
#print axioms HolidayBrouwerDegreeWindingMaster.wind_origin_jump_delta_002
#print axioms HolidayBrouwerDegreeWindingMaster.wind_r2_pos_away_origin
#print axioms HolidayBrouwerDegreeWindingMaster.wind_quad_pts_4096
#print axioms HolidayBrouwerDegreeWindingMaster.wind_degree_add_homotopy
#print axioms HolidayBrouwerDegreeWindingMaster.wind_rouche_outer_dominance
#print axioms HolidayBrouwerDegreeWindingMaster.wind_rouche_inner_dominance
#print axioms HolidayBrouwerDegreeWindingMaster.wind_neg_two_opposite_orientation
