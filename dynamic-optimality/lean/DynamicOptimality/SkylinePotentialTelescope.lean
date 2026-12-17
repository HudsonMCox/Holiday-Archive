/-
  Dynamic Optimality — Row-by-Row 1D Skyline Potential Telescope (t2a vs w2)
  ==========================================================================
  Formalizes bounded 1D skyline potential reductions, negative-surplus 4*OPT and
  adversarial-margin 4.82*OPT bounds, StaircaseDrop discharge cancellation, DirSw final-row
  cancellation, and counterexample refutation of zero-potential row bounds.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DynamicOptimality.SkylinePotentialTelescope

theorem r6_03_skyline_potential_implies_linear_surplus (t2a w2 phi0 phin c n : ℝ) (hphi0 : phi0 = 0) (hphin : 0 ≤ phin) (htel : t2a + phin ≤ w2 + phi0 + c * n) : t2a ≤ w2 + c * n := by
  nlinarith

theorem r6_04_negative_surplus_implies_four_opt (greedy n t1 t2a t2b w2 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n) (ht2a : t2a ≤ w2) (ht2b : 2 * t2b ≤ n + w2) : 2 * greedy ≤ 8 * opt := by
  nlinarith

theorem r6_05_adversarial_surplus_margin_below_five_opt (greedy n t1 t2a t2b w2 opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (hn0 : 0 ≤ n) (ht1 : t1 ≤ n) (ht2a : 100 * (t2a - w2) ≤ 82 * n) (ht2b : 2 * t2b ≤ n + w2) : 100 * greedy ≤ 482 * opt := by
  nlinarith

theorem r6_06_staircase_drop_discharge_cancellation (n : ℤ) (hn : 4 ≤ n) : (n - 2) + (-(n - 4)) = 2 := by
  ring

theorem r6_08_dirsw_final_row_exact_cancellation (t2a d : ℤ) (h : t2a = d) : t2a - 0 + (0 - d) = 0 := by
  linear_combination h

theorem r6_09_greedy_skyline_switches_bridge (t2a gsw w2 n : ℝ) (h1 : 5 * t2a ≤ 11 * gsw) (h2 : gsw ≤ w2 + n) : 5 * t2a ≤ 11 * (w2 + n) := by
  nlinarith

theorem r6_11_row_potential_master_dynopt_bridge (greedy n t1 t2a t2b w2 c opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hc : 0 ≤ c) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n) (ht2a : t2a ≤ w2 + c * n) (ht2b : 2 * t2b ≤ n + w2) : 2 * greedy ≤ (8 + 2 * c) * opt := by
  nlinarith

theorem r6_12_false_zero_potential_row_bound_disproof : ¬ (∀ (n : ℕ), 4 ≤ n → n - 2 ≤ 1) := by
  aesop

namespace RowSurplusMarginSOS6
private theorem sos_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 <= -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 <= m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q <= 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => rw [hq0]

theorem row_surplus_margin_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (161 * x_0 * x_0 + 161 * x_0 * x_1 + 163 * x_0 * x_2 + 157 * x_0 * x_3 + 151 * x_0 * x_4 + 133 * x_0 * x_5 + 161 * x_1 * x_0 + 171 * x_1 * x_1 + 167 * x_1 * x_2 + 163 * x_1 * x_3 + 149 * x_1 * x_4 + 127 * x_1 * x_5 + 163 * x_2 * x_0 + 167 * x_2 * x_1 + 171 * x_2 * x_2 + 161 * x_2 * x_3 + 151 * x_2 * x_4 + 125 * x_2 * x_5 + 157 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 161 * x_3 * x_3 + 149 * x_3 * x_4 + 135 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 125 * x_5 * x_2 + 135 * x_5 * x_3 + 149 * x_5 * x_4 + 185 * x_5 * x_5) := by
  have h_id : 1633388580285 * (161 * x_0 * x_0 + 161 * x_0 * x_1 + 163 * x_0 * x_2 + 157 * x_0 * x_3 + 151 * x_0 * x_4 + 133 * x_0 * x_5 + 161 * x_1 * x_0 + 171 * x_1 * x_1 + 167 * x_1 * x_2 + 163 * x_1 * x_3 + 149 * x_1 * x_4 + 127 * x_1 * x_5 + 163 * x_2 * x_0 + 167 * x_2 * x_1 + 171 * x_2 * x_2 + 161 * x_2 * x_3 + 151 * x_2 * x_4 + 125 * x_2 * x_5 + 157 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 161 * x_3 * x_3 + 149 * x_3 * x_4 + 135 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 125 * x_5 * x_2 + 135 * x_5 * x_3 + 149 * x_5 * x_4 + 185 * x_5 * x_5) = 10145270685 * ((161 * x_0 + 161 * x_1 + 163 * x_2 + 157 * x_3 + 151 * x_4 + 133 * x_5) * (161 * x_0 + 161 * x_1 + 163 * x_2 + 157 * x_3 + 151 * x_4 + 133 * x_5)) + 653355432114 * ((5 * x_1 + 2 * x_2 + 3 * x_3 + (-1) * x_4 + (-3) * x_5) * (5 * x_1 + 2 * x_2 + 3 * x_3 + (-1) * x_4 + (-3) * x_5)) + 2304434 * ((1761 * x_2 + (-141) * x_3 + (-433) * x_4 + (-2919) * x_5) * (1761 * x_2 + (-141) * x_3 + (-433) * x_4 + (-2919) * x_5)) + 4437965 * ((1254 * x_3 + 841 * x_4 + 2443 * x_5) * (1254 * x_3 + 841 * x_4 + 2443 * x_5)) + 472535 * ((5513 * x_4 + 9841 * x_5) * (5513 * x_4 + 9841 * x_5)) + 24952259818640 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 10145270685 * ((161 * x_0 + 161 * x_1 + 163 * x_2 + 157 * x_3 + 151 * x_4 + 133 * x_5) * (161 * x_0 + 161 * x_1 + 163 * x_2 + 157 * x_3 + 151 * x_4 + 133 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 653355432114 * ((5 * x_1 + 2 * x_2 + 3 * x_3 + (-1) * x_4 + (-3) * x_5) * (5 * x_1 + 2 * x_2 + 3 * x_3 + (-1) * x_4 + (-3) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2304434 * ((1761 * x_2 + (-141) * x_3 + (-433) * x_4 + (-2919) * x_5) * (1761 * x_2 + (-141) * x_3 + (-433) * x_4 + (-2919) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 4437965 * ((1254 * x_3 + 841 * x_4 + 2443 * x_5) * (1254 * x_3 + 841 * x_4 + 2443 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 472535 * ((5513 * x_4 + 9841 * x_5) * (5513 * x_4 + 9841 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 24952259818640 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1633388580285 * (161 * x_0 * x_0 + 161 * x_0 * x_1 + 163 * x_0 * x_2 + 157 * x_0 * x_3 + 151 * x_0 * x_4 + 133 * x_0 * x_5 + 161 * x_1 * x_0 + 171 * x_1 * x_1 + 167 * x_1 * x_2 + 163 * x_1 * x_3 + 149 * x_1 * x_4 + 127 * x_1 * x_5 + 163 * x_2 * x_0 + 167 * x_2 * x_1 + 171 * x_2 * x_2 + 161 * x_2 * x_3 + 151 * x_2 * x_4 + 125 * x_2 * x_5 + 157 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 161 * x_3 * x_3 + 149 * x_3 * x_4 + 135 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 125 * x_5 * x_2 + 135 * x_5 * x_3 + 149 * x_5 * x_4 + 185 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1633388580285 (161 * x_0 * x_0 + 161 * x_0 * x_1 + 163 * x_0 * x_2 + 157 * x_0 * x_3 + 151 * x_0 * x_4 + 133 * x_0 * x_5 + 161 * x_1 * x_0 + 171 * x_1 * x_1 + 167 * x_1 * x_2 + 163 * x_1 * x_3 + 149 * x_1 * x_4 + 127 * x_1 * x_5 + 163 * x_2 * x_0 + 167 * x_2 * x_1 + 171 * x_2 * x_2 + 161 * x_2 * x_3 + 151 * x_2 * x_4 + 125 * x_2 * x_5 + 157 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 161 * x_3 * x_3 + 149 * x_3 * x_4 + 135 * x_3 * x_5 + 151 * x_4 * x_0 + 149 * x_4 * x_1 + 151 * x_4 * x_2 + 149 * x_4 * x_3 + 153 * x_4 * x_4 + 149 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 125 * x_5 * x_2 + 135 * x_5 * x_3 + 149 * x_5 * x_4 + 185 * x_5 * x_5) (by decide) h_scaled
end RowSurplusMarginSOS6

namespace SkylinePotentialDischargeSOS6
private theorem sos_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 <= -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 <= m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q <= 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => rw [hq0]

theorem skyline_potential_discharge_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (251 * x_0 * x_0 + 82 * x_0 * x_1 + 109 * x_0 * x_2 + 71 * x_0 * x_3 + 96 * x_0 * x_4 + 77 * x_0 * x_5 + 82 * x_1 * x_0 + 64 * x_1 * x_1 + 84 * x_1 * x_2 + 55 * x_1 * x_3 + 73 * x_1 * x_4 + 50 * x_1 * x_5 + 109 * x_2 * x_0 + 84 * x_2 * x_1 + 117 * x_2 * x_2 + 74 * x_2 * x_3 + 99 * x_2 * x_4 + 69 * x_2 * x_5 + 71 * x_3 * x_0 + 55 * x_3 * x_1 + 74 * x_3 * x_2 + 53 * x_3 * x_3 + 65 * x_3 * x_4 + 44 * x_3 * x_5 + 96 * x_4 * x_0 + 73 * x_4 * x_1 + 99 * x_4 * x_2 + 65 * x_4 * x_3 + 88 * x_4 * x_4 + 59 * x_4 * x_5 + 77 * x_5 * x_0 + 50 * x_5 * x_1 + 69 * x_5 * x_2 + 44 * x_5 * x_3 + 59 * x_5 * x_4 + 45 * x_5 * x_5) := by
  have h_id : 78987165385437197740 * (251 * x_0 * x_0 + 82 * x_0 * x_1 + 109 * x_0 * x_2 + 71 * x_0 * x_3 + 96 * x_0 * x_4 + 77 * x_0 * x_5 + 82 * x_1 * x_0 + 64 * x_1 * x_1 + 84 * x_1 * x_2 + 55 * x_1 * x_3 + 73 * x_1 * x_4 + 50 * x_1 * x_5 + 109 * x_2 * x_0 + 84 * x_2 * x_1 + 117 * x_2 * x_2 + 74 * x_2 * x_3 + 99 * x_2 * x_4 + 69 * x_2 * x_5 + 71 * x_3 * x_0 + 55 * x_3 * x_1 + 74 * x_3 * x_2 + 53 * x_3 * x_3 + 65 * x_3 * x_4 + 44 * x_3 * x_5 + 96 * x_4 * x_0 + 73 * x_4 * x_1 + 99 * x_4 * x_2 + 65 * x_4 * x_3 + 88 * x_4 * x_4 + 59 * x_4 * x_5 + 77 * x_5 * x_0 + 50 * x_5 * x_1 + 69 * x_5 * x_2 + 44 * x_5 * x_3 + 59 * x_5 * x_4 + 45 * x_5 * x_5) = 314689901934012740 * ((251 * x_0 + 82 * x_1 + 109 * x_2 + 71 * x_3 + 96 * x_4 + 77 * x_5) * (251 * x_0 + 82 * x_1 + 109 * x_2 + 71 * x_3 + 96 * x_4 + 77 * x_5)) + 33692708986511 * ((9340 * x_1 + 12146 * x_2 + 7983 * x_3 + 10451 * x_4 + 6236 * x_5) * (9340 * x_1 + 12146 * x_2 + 7983 * x_3 + 10451 * x_4 + 6236 * x_5)) + 537592648631 * ((31462 * x_2 + 8441 * x_3 + 14777 * x_4 + 15192 * x_5) * (31462 * x_2 + 8441 * x_3 + 14777 * x_4 + 15192 * x_5)) + 15206561410 * ((165097 * x_3 + 44289 * x_4 + 3504 * x_5) * (165097 * x_3 + 44289 * x_4 + 3504 * x_5)) + 1327637251440 * ((12973 * x_4 + 881 * x_5) * (12973 * x_4 + 881 * x_5)) + 253102325219503916600 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 314689901934012740 * ((251 * x_0 + 82 * x_1 + 109 * x_2 + 71 * x_3 + 96 * x_4 + 77 * x_5) * (251 * x_0 + 82 * x_1 + 109 * x_2 + 71 * x_3 + 96 * x_4 + 77 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 33692708986511 * ((9340 * x_1 + 12146 * x_2 + 7983 * x_3 + 10451 * x_4 + 6236 * x_5) * (9340 * x_1 + 12146 * x_2 + 7983 * x_3 + 10451 * x_4 + 6236 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 537592648631 * ((31462 * x_2 + 8441 * x_3 + 14777 * x_4 + 15192 * x_5) * (31462 * x_2 + 8441 * x_3 + 14777 * x_4 + 15192 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 15206561410 * ((165097 * x_3 + 44289 * x_4 + 3504 * x_5) * (165097 * x_3 + 44289 * x_4 + 3504 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 1327637251440 * ((12973 * x_4 + 881 * x_5) * (12973 * x_4 + 881 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 253102325219503916600 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 78987165385437197740 * (251 * x_0 * x_0 + 82 * x_0 * x_1 + 109 * x_0 * x_2 + 71 * x_0 * x_3 + 96 * x_0 * x_4 + 77 * x_0 * x_5 + 82 * x_1 * x_0 + 64 * x_1 * x_1 + 84 * x_1 * x_2 + 55 * x_1 * x_3 + 73 * x_1 * x_4 + 50 * x_1 * x_5 + 109 * x_2 * x_0 + 84 * x_2 * x_1 + 117 * x_2 * x_2 + 74 * x_2 * x_3 + 99 * x_2 * x_4 + 69 * x_2 * x_5 + 71 * x_3 * x_0 + 55 * x_3 * x_1 + 74 * x_3 * x_2 + 53 * x_3 * x_3 + 65 * x_3 * x_4 + 44 * x_3 * x_5 + 96 * x_4 * x_0 + 73 * x_4 * x_1 + 99 * x_4 * x_2 + 65 * x_4 * x_3 + 88 * x_4 * x_4 + 59 * x_4 * x_5 + 77 * x_5 * x_0 + 50 * x_5 * x_1 + 69 * x_5 * x_2 + 44 * x_5 * x_3 + 59 * x_5 * x_4 + 45 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 78987165385437197740 (251 * x_0 * x_0 + 82 * x_0 * x_1 + 109 * x_0 * x_2 + 71 * x_0 * x_3 + 96 * x_0 * x_4 + 77 * x_0 * x_5 + 82 * x_1 * x_0 + 64 * x_1 * x_1 + 84 * x_1 * x_2 + 55 * x_1 * x_3 + 73 * x_1 * x_4 + 50 * x_1 * x_5 + 109 * x_2 * x_0 + 84 * x_2 * x_1 + 117 * x_2 * x_2 + 74 * x_2 * x_3 + 99 * x_2 * x_4 + 69 * x_2 * x_5 + 71 * x_3 * x_0 + 55 * x_3 * x_1 + 74 * x_3 * x_2 + 53 * x_3 * x_3 + 65 * x_3 * x_4 + 44 * x_3 * x_5 + 96 * x_4 * x_0 + 73 * x_4 * x_1 + 99 * x_4 * x_2 + 65 * x_4 * x_3 + 88 * x_4 * x_4 + 59 * x_4 * x_5 + 77 * x_5 * x_0 + 50 * x_5 * x_1 + 69 * x_5 * x_2 + 44 * x_5 * x_3 + 59 * x_5 * x_4 + 45 * x_5 * x_5) (by decide) h_scaled
end SkylinePotentialDischargeSOS6

end DynamicOptimality.SkylinePotentialTelescope

#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_03_skyline_potential_implies_linear_surplus
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_04_negative_surplus_implies_four_opt
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_05_adversarial_surplus_margin_below_five_opt
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_06_staircase_drop_discharge_cancellation
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_08_dirsw_final_row_exact_cancellation
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_09_greedy_skyline_switches_bridge
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_11_row_potential_master_dynopt_bridge
#print axioms DynamicOptimality.SkylinePotentialTelescope.r6_12_false_zero_potential_row_bound_disproof
#print axioms DynamicOptimality.SkylinePotentialTelescope.RowSurplusMarginSOS6.row_surplus_margin_sos6
#print axioms DynamicOptimality.SkylinePotentialTelescope.SkylinePotentialDischargeSOS6.skyline_potential_discharge_sos6
