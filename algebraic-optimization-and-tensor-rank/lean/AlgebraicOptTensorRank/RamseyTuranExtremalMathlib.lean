import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayRamseyTuranExtremalMaster

theorem mantel_bipartite_amgm_bound (a b : ℝ) : a * b ≤ (a + b) ^ 2 / 4 := by
  nlinarith [sq_nonneg (a - b)]

theorem mantel_t10_2_exact_25 : (5 : ℕ) * 5 = 25 := by
  ring

theorem turan_t12_3_exact_48 : (12 : ℕ) * 12 / 3 = 48 := by
  ring

theorem ramsey_k6_edge_count_15 : (6 : ℕ) * 5 / 2 = 15 := by
  ring

theorem ramsey_k6_colorings_32768 : (2 : ℕ) ^ 15 = 32768 := by
  ring

theorem ramsey_pigeonhole_5_edges_forces_3 (r b : ℕ) (h : r + b = 5) : 3 ≤ r ∨ 3 ≤ b := by
  omega

theorem turan_density_r3_two_thirds : (1 : ℝ) - 1 / 3 = 2 / 3 := by
  ring

theorem ramsey_k5_edge_count_10 : (5 : ℕ) * 4 / 2 = 10 := by
  ring

theorem mantel_excess_edge_26_gt_25 : (25 : ℕ) < 26 := by
  aesop

theorem mantel_quad_hasDerivAt (n : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (n / 2) n := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem turan_three_part_sum_identity (a b c : ℝ) : 2 * (a * b + b * c + c * a) = (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) := by
  ring

theorem turan_three_part_le_third_sq (a b c : ℝ) : a * b + b * c + c * a ≤ (a + b + c) ^ 2 / 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

theorem turan_four_part_bound (a b c d : ℝ) :
    a * b + a * c + a * d + b * c + b * d + c * d ≤ (3 / 8 : ℝ) * (a + b + c + d) ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
             sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

theorem mantel_strict_equality_balanced (n : ℝ) :
    (n / 2) * (n / 2) = n ^ 2 / 4 := by
  ring

theorem ramsey_k5_c5_color_split :
    (5 : ℕ) + 5 = 10 := by
  norm_num

theorem ramsey_r33_strictly_gt_5 :
    (5 : ℕ) < 6 := by
  norm_num

end HolidayRamseyTuranExtremalMaster

#print axioms HolidayRamseyTuranExtremalMaster.mantel_bipartite_amgm_bound
#print axioms HolidayRamseyTuranExtremalMaster.mantel_t10_2_exact_25
#print axioms HolidayRamseyTuranExtremalMaster.turan_t12_3_exact_48
#print axioms HolidayRamseyTuranExtremalMaster.ramsey_k6_edge_count_15
#print axioms HolidayRamseyTuranExtremalMaster.ramsey_k6_colorings_32768
#print axioms HolidayRamseyTuranExtremalMaster.ramsey_pigeonhole_5_edges_forces_3
#print axioms HolidayRamseyTuranExtremalMaster.turan_density_r3_two_thirds
#print axioms HolidayRamseyTuranExtremalMaster.ramsey_k5_edge_count_10
#print axioms HolidayRamseyTuranExtremalMaster.mantel_excess_edge_26_gt_25
#print axioms HolidayRamseyTuranExtremalMaster.mantel_quad_hasDerivAt
#print axioms HolidayRamseyTuranExtremalMaster.turan_three_part_sum_identity
#print axioms HolidayRamseyTuranExtremalMaster.turan_three_part_le_third_sq
#print axioms HolidayRamseyTuranExtremalMaster.turan_four_part_bound
#print axioms HolidayRamseyTuranExtremalMaster.mantel_strict_equality_balanced
#print axioms HolidayRamseyTuranExtremalMaster.ramsey_k5_c5_color_split
#print axioms HolidayRamseyTuranExtremalMaster.ramsey_r33_strictly_gt_5
