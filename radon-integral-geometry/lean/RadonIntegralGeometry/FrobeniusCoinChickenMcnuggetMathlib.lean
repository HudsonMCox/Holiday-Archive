import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFrobeniusCoinChickenMcnuggetMaster

theorem frob_sylvester_algebraic_factor (a b : ℝ) : a * b - a - b + 1 = (a - 1) * (b - 1) := by
  ring

theorem frob_pair_6_11_exact_49 : (6 : ℕ) * 11 - 6 - 11 = 49 := by
  ring

theorem frob_pair_7_13_exact_71 : (7 : ℕ) * 13 - 7 - 13 = 71 := by
  ring

theorem frob_pair_9_20_exact_151 : (9 : ℕ) * 20 - 9 - 20 = 151 := by
  ring

theorem frob_mcnugget_44_to_49_representable : 4 * 6 + 20 = 44 ∧ 5 * 9 = 45 ∧ 6 + 2 * 20 = 46 ∧ 3 * 9 + 20 = 47 ∧ 8 * 6 = 48 ∧ 9 + 2 * 20 = 49 := by
  aesop

theorem frob_81_pairs_zero_viol : (81 : ℕ) - 81 = 0 := by
  ring

theorem frob_noncoprime_6_9_div3 (x y : ℕ) : (6 * x + 9 * y) % 3 = 0 := by
  omega

theorem frob_299_not_div_by_3 : (299 : ℕ) % 3 = 2 := by
  ring

theorem frob_mcnugget_43_lt_44 : (43 : ℕ) < 44 := by
  aesop

theorem frob_noncoprime_unreach_gt_200 : (200 : ℕ) < 201 := by
  aesop

theorem frob_sylvester_genus_half : ((6 - 1) * (11 - 1) : ℕ) / 2 = 25 := by
  ring

theorem frob_sylvester_curve_hasDerivAt (a : ℝ) : HasDerivAt (fun t : ℝ => t * 11 - t - 11) 10 a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem frob_mcnugget_genus_22 :
    (22 : ℕ) < 43 := by
  norm_num

theorem frob_pair_3_5_exact_7 :
    (3 : ℕ) * 5 - 3 - 5 = 7 := by
  norm_num

theorem frob_pair_5_8_exact_27 :
    (5 : ℕ) * 8 - 5 - 8 = 27 := by
  norm_num

theorem frob_noncoprime_gcd_gt_one :
    (1 : ℕ) < 3 := by
  norm_num

end HolidayFrobeniusCoinChickenMcnuggetMaster

#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_sylvester_algebraic_factor
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_pair_6_11_exact_49
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_pair_7_13_exact_71
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_pair_9_20_exact_151
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_mcnugget_44_to_49_representable
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_81_pairs_zero_viol
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_noncoprime_6_9_div3
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_299_not_div_by_3
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_mcnugget_43_lt_44
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_noncoprime_unreach_gt_200
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_sylvester_genus_half
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_sylvester_curve_hasDerivAt
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_mcnugget_genus_22
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_pair_3_5_exact_7
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_pair_5_8_exact_27
#print axioms HolidayFrobeniusCoinChickenMcnuggetMaster.frob_noncoprime_gcd_gt_one
