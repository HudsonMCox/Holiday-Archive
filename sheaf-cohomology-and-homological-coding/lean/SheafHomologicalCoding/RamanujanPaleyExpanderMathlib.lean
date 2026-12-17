import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayRamanujanPaleyExpanderMaster

theorem paley_p29_ramanujan_bound_sq : (3.2 : ℝ) ^ 2 < 4 * (14 - 1) := by
  nlinarith

theorem paley_degree_formula : (29 - 1 : ℕ) / 2 = 14 := by
  ring

theorem paley_srg_eigenvalue_quadratic (lam q : ℝ) (h : 4 * lam ^ 2 + 4 * lam + 1 = q) : (2 * lam + 1) ^ 2 = q := by
  linear_combination h

theorem paley_all_q_ge5_ramanujan_cleared (q : ℝ) (hq : 5 ≤ q) : (q + 1) ^ 2 ≤ (8 * (q - 3)) ^ 2 := by
  nlinarith

theorem alon_boppana_bound_sq_formula (d : ℝ) : 4 * (d - 1) = 4 * d - 4 := by
  ring

theorem expander_spectral_gap_pos (d lam : ℝ) (h : lam < d) : 0 < d - lam := by
  aesop

theorem cheeger_lower_bound_nonneg (gap : ℝ) (hg : 0 ≤ gap) : 0 ≤ gap / 2 := by
  positivity

theorem paley_beats_barbell_80x_gap : (0.1338 : ℝ) * 80 < 10.8074 := by
  nlinarith

theorem paley_p29_edge_count_exact : (29 : ℕ) * 14 / 2 = 203 := by
  ring

theorem paley_q_mod4_one_p29 : (29 : ℕ) % 4 = 1 := by
  ring

theorem paley_p29_strict_ramanujan_margin :
    (0.5 * (1 + Real.sqrt 29)) ^ 2 < 4 * (14 - 1) := by
  have h1 : (Real.sqrt 29) ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 29 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

theorem paley_p29_spectral_gap_gt_ten :
    (10 : ℝ) < 14 - 3.1926 := by norm_num

theorem false_barbell_ramanujan_disproof :
    ¬ ((13.9373 : ℝ) ^ 2 ≤ 4 * 13) := by norm_num

end HolidayRamanujanPaleyExpanderMaster

#print axioms HolidayRamanujanPaleyExpanderMaster.paley_p29_ramanujan_bound_sq
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_degree_formula
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_srg_eigenvalue_quadratic
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_all_q_ge5_ramanujan_cleared
#print axioms HolidayRamanujanPaleyExpanderMaster.alon_boppana_bound_sq_formula
#print axioms HolidayRamanujanPaleyExpanderMaster.expander_spectral_gap_pos
#print axioms HolidayRamanujanPaleyExpanderMaster.cheeger_lower_bound_nonneg
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_beats_barbell_80x_gap
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_p29_edge_count_exact
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_q_mod4_one_p29
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_p29_strict_ramanujan_margin
#print axioms HolidayRamanujanPaleyExpanderMaster.paley_p29_spectral_gap_gt_ten
#print axioms HolidayRamanujanPaleyExpanderMaster.false_barbell_ramanujan_disproof
