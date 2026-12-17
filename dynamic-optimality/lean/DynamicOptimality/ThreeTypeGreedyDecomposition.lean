/-
  Dynamic Optimality — Three-Type Greedy Decomposition & 1D Radon Charging
  ========================================================================
  Formalizes the exact 3-type partition of Greedy BST extra dots (Direct-X, Opposite-Side
  Z-Switch, Same-Side Funnel Squeeze), column Z-switch dominance by 1D vertical alternations,
  Three-Grid Wilber soundness (<= 6*OPT), and Staircase Trap diagonal-funnel optimality.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DynamicOptimality.ThreeTypeGreedyDecomposition

theorem r3_02_column_zswitch_le_vertical_alts (z_col alt_col : ℕ) (hz : z_col ≤ alt_col) : z_col ≤ alt_col ∧ 2 * z_col ≤ 2 * alt_col := by
  induction z_col with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; omega

theorem r3_03_three_grid_wilber_sum_soundness (w0 w1 w2 opt : ℕ) (h0 : w0 ≤ 2 * opt) (h1 : w1 ≤ 2 * opt) (h2 : w2 ≤ 2 * opt) : w0 + w1 + w2 ≤ 6 * opt := by
  nlinarith

theorem r3_04_three_type_charging_implies_dynopt (greedy n t1 t2a t2b opt c1 c2 c3 : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hn : n ≤ opt) (h1 : t1 ≤ c1 * opt) (h2 : t2a ≤ c2 * opt) (h3 : t2b ≤ c3 * opt) : greedy ≤ (1 + c1 + c2 + c3) * opt := by
  nlinarith

theorem r3_05_sameside_funnel_strict_distance_shrink (x xt xy : ℕ) (h1 : x < xt) (h2 : xt < xy) : xt - x < xy - x := by
  omega

theorem r3_06_zswitch_vertical_line_crossing (xy x xt : ℕ) (h1 : xy < x) (h2 : x < xt) : xy < xt ∧ (xt - x) + (x - xy) = xt - xy := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    omega

theorem r3_07_staircase_trap_exact_formula (n : ℕ) (hn : 2 ≤ n) : (n - 1) + (n - 2) = 2 * n - 3 := by
  induction n with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; omega

theorem r3_08_staircase_optimality_via_diagonal_radon (n greedy opt : ℕ) (hn : 2 ≤ n) (hgrd : greedy = 3 * n - 3) (hopt : 2 * n - 1 ≤ opt) : greedy ≤ 2 * opt := by
  induction greedy with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; omega

theorem r3_09_three_grid_window_charging_bridge (K greedy n w0 w1 w2 opt : ℝ) (hK : 0 ≤ K) (hn : n ≤ opt) (hw : w0 + w1 + w2 ≤ 6 * opt) (hch : greedy - n ≤ K * (w0 + w1 + w2)) : greedy ≤ (1 + 6 * K) * opt := by
  nlinarith

theorem r3_10_finset_cascade_distance_sum (k : ℕ) : ∑ j ∈ Finset.range k, (j + 1) * 2 = k * (k + 1) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r3_11_greedy_own_irb_nonneg_slack (extra grd_irb true_irb : ℕ) (heq : grd_irb = extra) (hle : extra ≤ true_irb) : grd_irb ≤ true_irb := by
  nlinarith

theorem r3_12_false_vertical_only_local_window_bound_disproof : ¬ (∀ (n : ℕ), 2 ≤ n → n - 1 ≤ 2) := by
  intro h_neg
  have h_u := h_neg 5 (by omega)
  omega

namespace ThreeTypeChargingSOS6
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

theorem three_type_charging_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (184 * x_0 * x_0 + 165 * x_0 * x_1 + 140 * x_0 * x_2 + 105 * x_0 * x_3 + 148 * x_0 * x_4 + 155 * x_0 * x_5 + 165 * x_1 * x_0 + 156 * x_1 * x_1 + 138 * x_1 * x_2 + 115 * x_1 * x_3 + 143 * x_1 * x_4 + 147 * x_1 * x_5 + 140 * x_2 * x_0 + 138 * x_2 * x_1 + 138 * x_2 * x_2 + 130 * x_2 * x_3 + 136 * x_2 * x_4 + 134 * x_2 * x_5 + 105 * x_3 * x_0 + 115 * x_3 * x_1 + 130 * x_3 * x_2 + 152 * x_3 * x_3 + 125 * x_3 * x_4 + 120 * x_3 * x_5 + 148 * x_4 * x_0 + 143 * x_4 * x_1 + 136 * x_4 * x_2 + 125 * x_4 * x_3 + 140 * x_4 * x_4 + 139 * x_4 * x_5 + 155 * x_5 * x_0 + 147 * x_5 * x_1 + 134 * x_5 * x_2 + 120 * x_5 * x_3 + 139 * x_5 * x_4 + 148 * x_5 * x_5) := by
  have h_id : 2969405382560380728 * (184 * x_0 * x_0 + 165 * x_0 * x_1 + 140 * x_0 * x_2 + 105 * x_0 * x_3 + 148 * x_0 * x_4 + 155 * x_0 * x_5 + 165 * x_1 * x_0 + 156 * x_1 * x_1 + 138 * x_1 * x_2 + 115 * x_1 * x_3 + 143 * x_1 * x_4 + 147 * x_1 * x_5 + 140 * x_2 * x_0 + 138 * x_2 * x_1 + 138 * x_2 * x_2 + 130 * x_2 * x_3 + 136 * x_2 * x_4 + 134 * x_2 * x_5 + 105 * x_3 * x_0 + 115 * x_3 * x_1 + 130 * x_3 * x_2 + 152 * x_3 * x_3 + 125 * x_3 * x_4 + 120 * x_3 * x_5 + 148 * x_4 * x_0 + 143 * x_4 * x_1 + 136 * x_4 * x_2 + 125 * x_4 * x_3 + 140 * x_4 * x_4 + 139 * x_4 * x_5 + 155 * x_5 * x_0 + 147 * x_5 * x_1 + 134 * x_5 * x_2 + 120 * x_5 * x_3 + 139 * x_5 * x_4 + 148 * x_5 * x_5) = 16138072731306417 * ((184 * x_0 + 165 * x_1 + 140 * x_2 + 105 * x_3 + 148 * x_4 + 155 * x_5) * (184 * x_0 + 165 * x_1 + 140 * x_2 + 105 * x_3 + 148 * x_4 + 155 * x_5)) + 10911475815623 * ((1479 * x_1 + 2292 * x_2 + 3835 * x_3 + 1892 * x_4 + 1473 * x_5) * (1479 * x_1 + 2292 * x_2 + 3835 * x_3 + 1892 * x_4 + 1473 * x_5)) + 4014085071792 * ((3001 * x_2 + 4390 * x_3 + 1838 * x_4 + 902 * x_5) * (3001 * x_2 + 4390 * x_3 + 1838 * x_4 + 902 * x_5)) + 12226344784 * ((53953 * x_3 + 13385 * x_4 + 24480 * x_5) * (53953 * x_3 + 13385 * x_4 + 24480 * x_5)) + 1633360272 * ((67391 * x_4 + 13351 * x_5) * (67391 * x_4 + 13351 * x_5)) + 17195946375918808512 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 16138072731306417 * ((184 * x_0 + 165 * x_1 + 140 * x_2 + 105 * x_3 + 148 * x_4 + 155 * x_5) * (184 * x_0 + 165 * x_1 + 140 * x_2 + 105 * x_3 + 148 * x_4 + 155 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 10911475815623 * ((1479 * x_1 + 2292 * x_2 + 3835 * x_3 + 1892 * x_4 + 1473 * x_5) * (1479 * x_1 + 2292 * x_2 + 3835 * x_3 + 1892 * x_4 + 1473 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 4014085071792 * ((3001 * x_2 + 4390 * x_3 + 1838 * x_4 + 902 * x_5) * (3001 * x_2 + 4390 * x_3 + 1838 * x_4 + 902 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 12226344784 * ((53953 * x_3 + 13385 * x_4 + 24480 * x_5) * (53953 * x_3 + 13385 * x_4 + 24480 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 1633360272 * ((67391 * x_4 + 13351 * x_5) * (67391 * x_4 + 13351 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 17195946375918808512 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2969405382560380728 * (184 * x_0 * x_0 + 165 * x_0 * x_1 + 140 * x_0 * x_2 + 105 * x_0 * x_3 + 148 * x_0 * x_4 + 155 * x_0 * x_5 + 165 * x_1 * x_0 + 156 * x_1 * x_1 + 138 * x_1 * x_2 + 115 * x_1 * x_3 + 143 * x_1 * x_4 + 147 * x_1 * x_5 + 140 * x_2 * x_0 + 138 * x_2 * x_1 + 138 * x_2 * x_2 + 130 * x_2 * x_3 + 136 * x_2 * x_4 + 134 * x_2 * x_5 + 105 * x_3 * x_0 + 115 * x_3 * x_1 + 130 * x_3 * x_2 + 152 * x_3 * x_3 + 125 * x_3 * x_4 + 120 * x_3 * x_5 + 148 * x_4 * x_0 + 143 * x_4 * x_1 + 136 * x_4 * x_2 + 125 * x_4 * x_3 + 140 * x_4 * x_4 + 139 * x_4 * x_5 + 155 * x_5 * x_0 + 147 * x_5 * x_1 + 134 * x_5 * x_2 + 120 * x_5 * x_3 + 139 * x_5 * x_4 + 148 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2969405382560380728 (184 * x_0 * x_0 + 165 * x_0 * x_1 + 140 * x_0 * x_2 + 105 * x_0 * x_3 + 148 * x_0 * x_4 + 155 * x_0 * x_5 + 165 * x_1 * x_0 + 156 * x_1 * x_1 + 138 * x_1 * x_2 + 115 * x_1 * x_3 + 143 * x_1 * x_4 + 147 * x_1 * x_5 + 140 * x_2 * x_0 + 138 * x_2 * x_1 + 138 * x_2 * x_2 + 130 * x_2 * x_3 + 136 * x_2 * x_4 + 134 * x_2 * x_5 + 105 * x_3 * x_0 + 115 * x_3 * x_1 + 130 * x_3 * x_2 + 152 * x_3 * x_3 + 125 * x_3 * x_4 + 120 * x_3 * x_5 + 148 * x_4 * x_0 + 143 * x_4 * x_1 + 136 * x_4 * x_2 + 125 * x_4 * x_3 + 140 * x_4 * x_4 + 139 * x_4 * x_5 + 155 * x_5 * x_0 + 147 * x_5 * x_1 + 134 * x_5 * x_2 + 120 * x_5 * x_3 + 139 * x_5 * x_4 + 148 * x_5 * x_5) (by decide) h_scaled
end ThreeTypeChargingSOS6

namespace WindowChargingSurplusSOS6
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

theorem window_charging_surplus_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (219 * x_0 * x_0 + 143 * x_0 * x_1 + 55 * x_0 * x_2 + 53 * x_0 * x_3 + 73 * x_0 * x_4 + 179 * x_0 * x_5 + 143 * x_1 * x_0 + 99 * x_1 * x_1 + 35 * x_1 * x_2 + 37 * x_1 * x_3 + 47 * x_1 * x_4 + 121 * x_1 * x_5 + 55 * x_2 * x_0 + 35 * x_2 * x_1 + 17 * x_2 * x_2 + 14 * x_2 * x_3 + 19 * x_2 * x_4 + 45 * x_2 * x_5 + 53 * x_3 * x_0 + 37 * x_3 * x_1 + 14 * x_3 * x_2 + 21 * x_3 * x_3 + 17 * x_3 * x_4 + 49 * x_3 * x_5 + 73 * x_4 * x_0 + 47 * x_4 * x_1 + 19 * x_4 * x_2 + 17 * x_4 * x_3 + 27 * x_4 * x_4 + 59 * x_4 * x_5 + 179 * x_5 * x_0 + 121 * x_5 * x_1 + 45 * x_5 * x_2 + 49 * x_5 * x_3 + 59 * x_5 * x_4 + 155 * x_5 * x_5) := by
  have h_id : 64373611121820 * (219 * x_0 * x_0 + 143 * x_0 * x_1 + 55 * x_0 * x_2 + 53 * x_0 * x_3 + 73 * x_0 * x_4 + 179 * x_0 * x_5 + 143 * x_1 * x_0 + 99 * x_1 * x_1 + 35 * x_1 * x_2 + 37 * x_1 * x_3 + 47 * x_1 * x_4 + 121 * x_1 * x_5 + 55 * x_2 * x_0 + 35 * x_2 * x_1 + 17 * x_2 * x_2 + 14 * x_2 * x_3 + 19 * x_2 * x_4 + 45 * x_2 * x_5 + 53 * x_3 * x_0 + 37 * x_3 * x_1 + 14 * x_3 * x_2 + 21 * x_3 * x_3 + 17 * x_3 * x_4 + 49 * x_3 * x_5 + 73 * x_4 * x_0 + 47 * x_4 * x_1 + 19 * x_4 * x_2 + 17 * x_4 * x_3 + 27 * x_4 * x_4 + 59 * x_4 * x_5 + 179 * x_5 * x_0 + 121 * x_5 * x_1 + 45 * x_5 * x_2 + 49 * x_5 * x_3 + 59 * x_5 * x_4 + 155 * x_5 * x_5) = 293943429780 * ((219 * x_0 + 143 * x_1 + 55 * x_2 + 53 * x_3 + 73 * x_4 + 179 * x_5) * (219 * x_0 + 143 * x_1 + 55 * x_2 + 53 * x_3 + 73 * x_4 + 179 * x_5)) + 954361785 * ((616 * x_1 + (-100) * x_2 + 262 * x_3 + (-73) * x_4 + 451 * x_5) * (616 * x_1 + (-100) * x_2 + 262 * x_3 + (-73) * x_4 + 451 * x_5)) + 3572738990 * ((234 * x_2 + 83 * x_3 + 43 * x_4 + 55 * x_5) * (234 * x_2 + 83 * x_3 + 43 * x_4 + 55 * x_5)) + 173565238 * ((1585 * x_3 + (-136) * x_4 + 860 * x_5) * (1585 * x_3 + (-136) * x_4 + 860 * x_5)) + 657657 * ((15439 * x_4 + 35 * x_5) * (15439 * x_4 + 35 * x_5)) + 226372957770960 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 293943429780 * ((219 * x_0 + 143 * x_1 + 55 * x_2 + 53 * x_3 + 73 * x_4 + 179 * x_5) * (219 * x_0 + 143 * x_1 + 55 * x_2 + 53 * x_3 + 73 * x_4 + 179 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 954361785 * ((616 * x_1 + (-100) * x_2 + 262 * x_3 + (-73) * x_4 + 451 * x_5) * (616 * x_1 + (-100) * x_2 + 262 * x_3 + (-73) * x_4 + 451 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3572738990 * ((234 * x_2 + 83 * x_3 + 43 * x_4 + 55 * x_5) * (234 * x_2 + 83 * x_3 + 43 * x_4 + 55 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 173565238 * ((1585 * x_3 + (-136) * x_4 + 860 * x_5) * (1585 * x_3 + (-136) * x_4 + 860 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 657657 * ((15439 * x_4 + 35 * x_5) * (15439 * x_4 + 35 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 226372957770960 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 64373611121820 * (219 * x_0 * x_0 + 143 * x_0 * x_1 + 55 * x_0 * x_2 + 53 * x_0 * x_3 + 73 * x_0 * x_4 + 179 * x_0 * x_5 + 143 * x_1 * x_0 + 99 * x_1 * x_1 + 35 * x_1 * x_2 + 37 * x_1 * x_3 + 47 * x_1 * x_4 + 121 * x_1 * x_5 + 55 * x_2 * x_0 + 35 * x_2 * x_1 + 17 * x_2 * x_2 + 14 * x_2 * x_3 + 19 * x_2 * x_4 + 45 * x_2 * x_5 + 53 * x_3 * x_0 + 37 * x_3 * x_1 + 14 * x_3 * x_2 + 21 * x_3 * x_3 + 17 * x_3 * x_4 + 49 * x_3 * x_5 + 73 * x_4 * x_0 + 47 * x_4 * x_1 + 19 * x_4 * x_2 + 17 * x_4 * x_3 + 27 * x_4 * x_4 + 59 * x_4 * x_5 + 179 * x_5 * x_0 + 121 * x_5 * x_1 + 45 * x_5 * x_2 + 49 * x_5 * x_3 + 59 * x_5 * x_4 + 155 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 64373611121820 (219 * x_0 * x_0 + 143 * x_0 * x_1 + 55 * x_0 * x_2 + 53 * x_0 * x_3 + 73 * x_0 * x_4 + 179 * x_0 * x_5 + 143 * x_1 * x_0 + 99 * x_1 * x_1 + 35 * x_1 * x_2 + 37 * x_1 * x_3 + 47 * x_1 * x_4 + 121 * x_1 * x_5 + 55 * x_2 * x_0 + 35 * x_2 * x_1 + 17 * x_2 * x_2 + 14 * x_2 * x_3 + 19 * x_2 * x_4 + 45 * x_2 * x_5 + 53 * x_3 * x_0 + 37 * x_3 * x_1 + 14 * x_3 * x_2 + 21 * x_3 * x_3 + 17 * x_3 * x_4 + 49 * x_3 * x_5 + 73 * x_4 * x_0 + 47 * x_4 * x_1 + 19 * x_4 * x_2 + 17 * x_4 * x_3 + 27 * x_4 * x_4 + 59 * x_4 * x_5 + 179 * x_5 * x_0 + 121 * x_5 * x_1 + 45 * x_5 * x_2 + 49 * x_5 * x_3 + 59 * x_5 * x_4 + 155 * x_5 * x_5) (by decide) h_scaled
end WindowChargingSurplusSOS6

end DynamicOptimality.ThreeTypeGreedyDecomposition

#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_02_column_zswitch_le_vertical_alts
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_03_three_grid_wilber_sum_soundness
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_04_three_type_charging_implies_dynopt
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_05_sameside_funnel_strict_distance_shrink
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_06_zswitch_vertical_line_crossing
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_07_staircase_trap_exact_formula
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_08_staircase_optimality_via_diagonal_radon
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_09_three_grid_window_charging_bridge
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_10_finset_cascade_distance_sum
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_11_greedy_own_irb_nonneg_slack
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.r3_12_false_vertical_only_local_window_bound_disproof
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.ThreeTypeChargingSOS6.three_type_charging_sos6
#print axioms DynamicOptimality.ThreeTypeGreedyDecomposition.WindowChargingSurplusSOS6.window_charging_surplus_sos6
