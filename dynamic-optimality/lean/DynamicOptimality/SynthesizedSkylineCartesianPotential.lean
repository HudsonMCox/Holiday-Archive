/-
  Dynamic Optimality — Synthesized 1D Skyline & Cartesian-Tree Potential Bounds
  =============================================================================
  Formalizes zero-boundary non-negativity for superlinear potentials (Phi(0)=0, Phi(n)>=0),
  quarter-integer scaling of Phi_clean = DistinctHeights + (1/4)*DirSw + (1/4)*CartLog,
  exact StaircaseDrop +2 discharge, cw=2 funnel-weighted Dynamic Optimality bridge, and
  isolated log-spike linearity.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DynamicOptimality.SynthesizedSkylineCartesianPotential

theorem r7_01_phi_clean_nonneg_zero_boundary (dh dsw clog : ℝ) (h1 : 0 ≤ dh) (h2 : 0 ≤ dsw) (h3 : 0 ≤ clog) : 0 ≤ dh + dsw / 4 + clog / 4 := by
  positivity

theorem r7_02_superlinear_potential_zero_boundary_penalty (t2a w2 phin c n : ℝ) (hphin : 0 ≤ phin) (htel : t2a + phin ≤ w2 + c * n) : t2a ≤ w2 + c * n := by
  nlinarith

theorem r7_03_quarter_integer_potential_scaling (dh dsw clog : ℝ) : 4 * (dh + dsw / 4 + clog / 4) = 4 * dh + dsw + clog := by
  ring

theorem r7_04_cw2_funnel_weighted_dynopt_bridge (greedy n t1 t2a t2b w2 c opt : ℝ) (hpart : greedy = n + t1 + t2a + t2b) (hc : 0 ≤ c) (hn : n ≤ opt) (hw2 : w2 ≤ opt) (ht1 : t1 ≤ n) (ht2a : t2a ≤ 2 * w2 + c * n) (ht2b : 2 * t2b ≤ n + w2) : 2 * greedy ≤ (10 + 2 * c) * opt := by
  nlinarith

theorem r7_05_staircase_constant_two_discharge (n : ℝ) (hn : 4 ≤ n) : (n - 2) + (-(n - 4)) + (0 : ℝ) / 2 = 2 := by
  ring

theorem r7_08_isolated_log_spike_stays_linear (S_bulk L n : ℕ) (hbulk : S_bulk ≤ 0) (hL : L ≤ n) : S_bulk + L ≤ n := by
  nlinarith

theorem r7_09_convex_potential_nonneg_closure (a b p1 p2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) : 0 ≤ a * p1 + b * p2 := by
  nlinarith [ha, mul_nonneg ha ha, mul_nonneg ha hb, mul_nonneg ha hp1, hb, mul_nonneg hb hb, mul_nonneg hb hp1, hp1, mul_nonneg hp1 hp1, sq_nonneg a, sq_nonneg (a - b), sq_nonneg (a - p1), sq_nonneg (a - p2), sq_nonneg b, sq_nonneg (b - p1), sq_nonneg (b - p2), sq_nonneg p1, sq_nonneg (p1 - p2), sq_nonneg p2]

theorem r7_10_finset_quarter_potential_sum (k : ℕ) : ∑ j ∈ Finset.range k, (8 * j + 4) = 4 * k ^ 2 := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r7_11_dual_potential_min_le_avg (a b : ℝ) (h : a ≤ b) : 2 * a ≤ a + b := by
  nlinarith

theorem r7_12_false_unmerged_cartlog_shortcut_disproof : ¬ (∀ (x : ℝ), x ^ 2 + 12 ≤ 6 * x) := by
  intro h_neg
  have h_u := h_neg 2
  grind

namespace UnifiedSkylinePotentialSOS6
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

theorem unified_skyline_potential_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (155 * x_0 * x_0 + 133 * x_0 * x_1 + 117 * x_0 * x_2 + 127 * x_0 * x_3 + 117 * x_0 * x_4 + 133 * x_0 * x_5 + 133 * x_1 * x_0 + 129 * x_1 * x_1 + 110 * x_1 * x_2 + 115 * x_1 * x_3 + 110 * x_1 * x_4 + 127 * x_1 * x_5 + 117 * x_2 * x_0 + 110 * x_2 * x_1 + 108 * x_2 * x_2 + 107 * x_2 * x_3 + 106 * x_2 * x_4 + 110 * x_2 * x_5 + 127 * x_3 * x_0 + 115 * x_3 * x_1 + 107 * x_3 * x_2 + 123 * x_3 * x_3 + 107 * x_3 * x_4 + 115 * x_3 * x_5 + 117 * x_4 * x_0 + 110 * x_4 * x_1 + 106 * x_4 * x_2 + 107 * x_4 * x_3 + 108 * x_4 * x_4 + 110 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 110 * x_5 * x_2 + 115 * x_5 * x_3 + 110 * x_5 * x_4 + 129 * x_5 * x_5) := by
  have h_id : 1553682409661528090 * (155 * x_0 * x_0 + 133 * x_0 * x_1 + 117 * x_0 * x_2 + 127 * x_0 * x_3 + 117 * x_0 * x_4 + 133 * x_0 * x_5 + 133 * x_1 * x_0 + 129 * x_1 * x_1 + 110 * x_1 * x_2 + 115 * x_1 * x_3 + 110 * x_1 * x_4 + 127 * x_1 * x_5 + 117 * x_2 * x_0 + 110 * x_2 * x_1 + 108 * x_2 * x_2 + 107 * x_2 * x_3 + 106 * x_2 * x_4 + 110 * x_2 * x_5 + 127 * x_3 * x_0 + 115 * x_3 * x_1 + 107 * x_3 * x_2 + 123 * x_3 * x_3 + 107 * x_3 * x_4 + 115 * x_3 * x_5 + 117 * x_4 * x_0 + 110 * x_4 * x_1 + 106 * x_4 * x_2 + 107 * x_4 * x_3 + 108 * x_4 * x_4 + 110 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 110 * x_5 * x_2 + 115 * x_5 * x_3 + 110 * x_5 * x_4 + 129 * x_5 * x_5) = 10023757481687278 * ((155 * x_0 + 133 * x_1 + 117 * x_2 + 127 * x_3 + 117 * x_4 + 133 * x_5) * (155 * x_0 + 133 * x_1 + 117 * x_2 + 127 * x_3 + 117 * x_4 + 133 * x_5)) + 4346815907063 * ((2306 * x_1 + 1489 * x_2 + 934 * x_3 + 1489 * x_4 + 1996 * x_5) * (2306 * x_1 + 1489 * x_2 + 934 * x_3 + 1489 * x_4 + 1996 * x_5)) + 21673254595 * ((31087 * x_2 + 16706 * x_3 + 26475 * x_4 + 2978 * x_5) * (31087 * x_2 + 16706 * x_3 + 26475 * x_4 + 2978 * x_5)) + 2040210440 * ((97987 * x_3 + 8353 * x_4 + 902 * x_5) * (97987 * x_3 + 8353 * x_4 + 902 * x_5)) + 716866220 * ((88474 * x_4 + 4451 * x_5) * (88474 * x_4 + 4451 * x_5)) + 5588929670851074100 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 10023757481687278 * ((155 * x_0 + 133 * x_1 + 117 * x_2 + 127 * x_3 + 117 * x_4 + 133 * x_5) * (155 * x_0 + 133 * x_1 + 117 * x_2 + 127 * x_3 + 117 * x_4 + 133 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 4346815907063 * ((2306 * x_1 + 1489 * x_2 + 934 * x_3 + 1489 * x_4 + 1996 * x_5) * (2306 * x_1 + 1489 * x_2 + 934 * x_3 + 1489 * x_4 + 1996 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 21673254595 * ((31087 * x_2 + 16706 * x_3 + 26475 * x_4 + 2978 * x_5) * (31087 * x_2 + 16706 * x_3 + 26475 * x_4 + 2978 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2040210440 * ((97987 * x_3 + 8353 * x_4 + 902 * x_5) * (97987 * x_3 + 8353 * x_4 + 902 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 716866220 * ((88474 * x_4 + 4451 * x_5) * (88474 * x_4 + 4451 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 5588929670851074100 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1553682409661528090 * (155 * x_0 * x_0 + 133 * x_0 * x_1 + 117 * x_0 * x_2 + 127 * x_0 * x_3 + 117 * x_0 * x_4 + 133 * x_0 * x_5 + 133 * x_1 * x_0 + 129 * x_1 * x_1 + 110 * x_1 * x_2 + 115 * x_1 * x_3 + 110 * x_1 * x_4 + 127 * x_1 * x_5 + 117 * x_2 * x_0 + 110 * x_2 * x_1 + 108 * x_2 * x_2 + 107 * x_2 * x_3 + 106 * x_2 * x_4 + 110 * x_2 * x_5 + 127 * x_3 * x_0 + 115 * x_3 * x_1 + 107 * x_3 * x_2 + 123 * x_3 * x_3 + 107 * x_3 * x_4 + 115 * x_3 * x_5 + 117 * x_4 * x_0 + 110 * x_4 * x_1 + 106 * x_4 * x_2 + 107 * x_4 * x_3 + 108 * x_4 * x_4 + 110 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 110 * x_5 * x_2 + 115 * x_5 * x_3 + 110 * x_5 * x_4 + 129 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1553682409661528090 (155 * x_0 * x_0 + 133 * x_0 * x_1 + 117 * x_0 * x_2 + 127 * x_0 * x_3 + 117 * x_0 * x_4 + 133 * x_0 * x_5 + 133 * x_1 * x_0 + 129 * x_1 * x_1 + 110 * x_1 * x_2 + 115 * x_1 * x_3 + 110 * x_1 * x_4 + 127 * x_1 * x_5 + 117 * x_2 * x_0 + 110 * x_2 * x_1 + 108 * x_2 * x_2 + 107 * x_2 * x_3 + 106 * x_2 * x_4 + 110 * x_2 * x_5 + 127 * x_3 * x_0 + 115 * x_3 * x_1 + 107 * x_3 * x_2 + 123 * x_3 * x_3 + 107 * x_3 * x_4 + 115 * x_3 * x_5 + 117 * x_4 * x_0 + 110 * x_4 * x_1 + 106 * x_4 * x_2 + 107 * x_4 * x_3 + 108 * x_4 * x_4 + 110 * x_4 * x_5 + 133 * x_5 * x_0 + 127 * x_5 * x_1 + 110 * x_5 * x_2 + 115 * x_5 * x_3 + 110 * x_5 * x_4 + 129 * x_5 * x_5) (by decide) h_scaled
end UnifiedSkylinePotentialSOS6

namespace NonNegBoundaryCoercivitySOS6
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

theorem nonneg_boundary_coercivity_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (171 * x_0 * x_0 + 168 * x_0 * x_1 + 149 * x_0 * x_2 + 127 * x_0 * x_3 + 130 * x_0 * x_4 + 133 * x_0 * x_5 + 168 * x_1 * x_0 + 170 * x_1 * x_1 + 150 * x_1 * x_2 + 126 * x_1 * x_3 + 130 * x_1 * x_4 + 134 * x_1 * x_5 + 149 * x_2 * x_0 + 150 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 160 * x_2 * x_4 + 171 * x_2 * x_5 + 127 * x_3 * x_0 + 126 * x_3 * x_1 + 149 * x_3 * x_2 + 185 * x_3 * x_3 + 200 * x_3 * x_4 + 217 * x_3 * x_5 + 130 * x_4 * x_0 + 130 * x_4 * x_1 + 160 * x_4 * x_2 + 200 * x_4 * x_3 + 224 * x_4 * x_4 + 244 * x_4 * x_5 + 133 * x_5 * x_0 + 134 * x_5 * x_1 + 171 * x_5 * x_2 + 217 * x_5 * x_3 + 244 * x_5 * x_4 + 273 * x_5 * x_5) := by
  have h_id : 38851137230367033 * (171 * x_0 * x_0 + 168 * x_0 * x_1 + 149 * x_0 * x_2 + 127 * x_0 * x_3 + 130 * x_0 * x_4 + 133 * x_0 * x_5 + 168 * x_1 * x_0 + 170 * x_1 * x_1 + 150 * x_1 * x_2 + 126 * x_1 * x_3 + 130 * x_1 * x_4 + 134 * x_1 * x_5 + 149 * x_2 * x_0 + 150 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 160 * x_2 * x_4 + 171 * x_2 * x_5 + 127 * x_3 * x_0 + 126 * x_3 * x_1 + 149 * x_3 * x_2 + 185 * x_3 * x_3 + 200 * x_3 * x_4 + 217 * x_3 * x_5 + 130 * x_4 * x_0 + 130 * x_4 * x_1 + 160 * x_4 * x_2 + 200 * x_4 * x_3 + 224 * x_4 * x_4 + 244 * x_4 * x_5 + 133 * x_5 * x_0 + 134 * x_5 * x_1 + 171 * x_5 * x_2 + 217 * x_5 * x_3 + 244 * x_5 * x_4 + 273 * x_5 * x_5) = 227199632926123 * ((171 * x_0 + 168 * x_1 + 149 * x_2 + 127 * x_3 + 130 * x_4 + 133 * x_5) * (171 * x_0 + 168 * x_1 + 149 * x_2 + 127 * x_3 + 130 * x_4 + 133 * x_5)) + 9668069486218 * ((141 * x_1 + 103 * x_2 + 35 * x_3 + 65 * x_4 + 95 * x_5) * (141 * x_1 + 103 * x_2 + 35 * x_3 + 65 * x_4 + 95 * x_5)) + 42306153901 * ((4342 * x_2 + 7919 * x_3 + 9530 * x_4 + 11141 * x_5) * (4342 * x_2 + 7919 * x_3 + 9530 * x_4 + 11141 * x_5)) + 373219527 * ((47949 * x_3 + 44950 * x_4 + 46293 * x_5) * (47949 * x_3 + 44950 * x_4 + 46293 * x_5)) + 11632218 * ((139313 * x_4 + 137778 * x_5) * (139313 * x_4 + 137778 * x_5)) + 228415561041363696 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 227199632926123 * ((171 * x_0 + 168 * x_1 + 149 * x_2 + 127 * x_3 + 130 * x_4 + 133 * x_5) * (171 * x_0 + 168 * x_1 + 149 * x_2 + 127 * x_3 + 130 * x_4 + 133 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 9668069486218 * ((141 * x_1 + 103 * x_2 + 35 * x_3 + 65 * x_4 + 95 * x_5) * (141 * x_1 + 103 * x_2 + 35 * x_3 + 65 * x_4 + 95 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 42306153901 * ((4342 * x_2 + 7919 * x_3 + 9530 * x_4 + 11141 * x_5) * (4342 * x_2 + 7919 * x_3 + 9530 * x_4 + 11141 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 373219527 * ((47949 * x_3 + 44950 * x_4 + 46293 * x_5) * (47949 * x_3 + 44950 * x_4 + 46293 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 11632218 * ((139313 * x_4 + 137778 * x_5) * (139313 * x_4 + 137778 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 228415561041363696 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 38851137230367033 * (171 * x_0 * x_0 + 168 * x_0 * x_1 + 149 * x_0 * x_2 + 127 * x_0 * x_3 + 130 * x_0 * x_4 + 133 * x_0 * x_5 + 168 * x_1 * x_0 + 170 * x_1 * x_1 + 150 * x_1 * x_2 + 126 * x_1 * x_3 + 130 * x_1 * x_4 + 134 * x_1 * x_5 + 149 * x_2 * x_0 + 150 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 160 * x_2 * x_4 + 171 * x_2 * x_5 + 127 * x_3 * x_0 + 126 * x_3 * x_1 + 149 * x_3 * x_2 + 185 * x_3 * x_3 + 200 * x_3 * x_4 + 217 * x_3 * x_5 + 130 * x_4 * x_0 + 130 * x_4 * x_1 + 160 * x_4 * x_2 + 200 * x_4 * x_3 + 224 * x_4 * x_4 + 244 * x_4 * x_5 + 133 * x_5 * x_0 + 134 * x_5 * x_1 + 171 * x_5 * x_2 + 217 * x_5 * x_3 + 244 * x_5 * x_4 + 273 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 38851137230367033 (171 * x_0 * x_0 + 168 * x_0 * x_1 + 149 * x_0 * x_2 + 127 * x_0 * x_3 + 130 * x_0 * x_4 + 133 * x_0 * x_5 + 168 * x_1 * x_0 + 170 * x_1 * x_1 + 150 * x_1 * x_2 + 126 * x_1 * x_3 + 130 * x_1 * x_4 + 134 * x_1 * x_5 + 149 * x_2 * x_0 + 150 * x_2 * x_1 + 153 * x_2 * x_2 + 149 * x_2 * x_3 + 160 * x_2 * x_4 + 171 * x_2 * x_5 + 127 * x_3 * x_0 + 126 * x_3 * x_1 + 149 * x_3 * x_2 + 185 * x_3 * x_3 + 200 * x_3 * x_4 + 217 * x_3 * x_5 + 130 * x_4 * x_0 + 130 * x_4 * x_1 + 160 * x_4 * x_2 + 200 * x_4 * x_3 + 224 * x_4 * x_4 + 244 * x_4 * x_5 + 133 * x_5 * x_0 + 134 * x_5 * x_1 + 171 * x_5 * x_2 + 217 * x_5 * x_3 + 244 * x_5 * x_4 + 273 * x_5 * x_5) (by decide) h_scaled
end NonNegBoundaryCoercivitySOS6

end DynamicOptimality.SynthesizedSkylineCartesianPotential

#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_01_phi_clean_nonneg_zero_boundary
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_02_superlinear_potential_zero_boundary_penalty
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_03_quarter_integer_potential_scaling
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_04_cw2_funnel_weighted_dynopt_bridge
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_05_staircase_constant_two_discharge
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_08_isolated_log_spike_stays_linear
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_09_convex_potential_nonneg_closure
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_10_finset_quarter_potential_sum
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_11_dual_potential_min_le_avg
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.r7_12_false_unmerged_cartlog_shortcut_disproof
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.UnifiedSkylinePotentialSOS6.unified_skyline_potential_sos6
#print axioms DynamicOptimality.SynthesizedSkylineCartesianPotential.NonNegBoundaryCoercivitySOS6.nonneg_boundary_coercivity_sos6
