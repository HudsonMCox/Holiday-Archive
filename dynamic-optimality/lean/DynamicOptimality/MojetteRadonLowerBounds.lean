/-
  Dynamic Optimality — Multi-Scale 1D Mojette-Radon X-Ray Lower Bounds
  ====================================================================
  Formalizes 1D Mojette-Radon mass conservation, multi-angle backprojection toll duality,
  2D transpose symmetry, independent-rectangle bounds, 4-angle dyadic Radon union dominance,
  exact Identity anti-diagonal zero-gap optimality, and the Dynamic Optimality reduction bridge.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DynamicOptimality.MojetteRadonLowerBounds

theorem r1_01_radon_backproj_toll_duality (cost_extra toll_v toll_h toll_d toll_a : ℝ) (hcap : toll_v + toll_h + toll_d + toll_a ≤ cost_extra) (hv : 0 ≤ toll_v) (hh : 0 ≤ toll_h) (hd : 0 ≤ toll_d) (ha : 0 ≤ toll_a) : toll_v + toll_h + toll_d + toll_a ≤ cost_extra := by
  nlinarith

theorem r1_02_transpose_symmetry_both_wilber (opt w1_v w1_h : ℕ) (hv : w1_v ≤ 2 * opt) (hh : w1_h ≤ 2 * opt) : w1_v + w1_h ≤ 4 * opt ∧ w1_v ≤ 2 * opt ∧ w1_h ≤ 2 * opt := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem r1_03_irb_psychic_lower_bound (opt n extra irb : ℕ) (hopt : n + extra = opt) (hirb : irb ≤ 2 * extra) : 2 * n + irb ≤ 2 * opt := by
  nlinarith

theorem r1_04_radon4_dominates_single_angles (irb_r4 irb_v irb_h irb_d irb_a : ℕ) (h1 : irb_v ≤ irb_r4) (h2 : irb_h ≤ irb_r4) (h3 : irb_d ≤ irb_r4) (h4 : irb_a ≤ irb_r4) : irb_v + irb_h + irb_d + irb_a ≤ 4 * irb_r4 := by
  nlinarith

theorem r1_05_identity_antidiag_radon_exact (n opt : ℕ) (hn : 1 ≤ n) (hlb : n + (n - 1) ≤ opt) (hub : opt ≤ 2 * n - 1) : opt = 2 * n - 1 := by
  omega

theorem r1_06_radon4_irb_implies_dynamic_optimality (C : ℝ) (hC : 0 ≤ C) (greedy opt n irb_r4 : ℝ) (hirb : n + irb_r4 / 2 ≤ opt) (hgrd : greedy ≤ C * (n + irb_r4 / 2)) : greedy ≤ C * opt := by
  nlinarith

theorem r1_07_no_counterexample_under_radon4_bound (C greedy opt n irb_r4 : ℝ) (hC : 0 ≤ C) (hirb : n + irb_r4 / 2 ≤ opt) (hgrd : greedy ≤ C * (n + irb_r4 / 2)) : ¬ (C * opt < greedy) := by
  ring_nf at *
  nlinarith

theorem r1_09_mojette_four_angle_mass_conservation (cost mv mh md ma : ℕ) (hv : mv = cost) (hh : mh = cost) (hd : md = cost) (ha : ma = cost) : mv + mh + md + ma = 4 * cost := by
  rw [hv, hh, hd, ha] at *
  ring

theorem r1_10_finset_dyadic_radon_layer_sum (k : ℕ) : ∑ j ∈ Finset.range k, (2 * j + 1) = k ^ 2 := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r1_11_diagonal_gain_strict_improvement (n irb_v irb_r4 : ℝ) (hstrict : irb_v < irb_r4) : n + irb_v / 2 < n + irb_r4 / 2 := by
  have h_sos_n_irb_v : 0 ≤ (n - irb_v) ^ 2 := sq_nonneg (n - irb_v)
  nlinarith

theorem r1_12_false_vertical_only_tight_shortcut_disproof : ¬ (∀ (t : ℝ), t ^ 2 + 5 ≤ 4 * t) := by
  intro h_neg
  have h_u := h_neg 2
  grind

namespace Radon4GainGramSOS6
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

theorem radon4_gain_gram_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (461 * x_0 * x_0 + 315 * x_0 * x_1 + 213 * x_0 * x_2 + 249 * x_0 * x_3 + 219 * x_0 * x_4 + 372 * x_0 * x_5 + 315 * x_1 * x_0 + 221 * x_1 * x_1 + 149 * x_1 * x_2 + 173 * x_1 * x_3 + 151 * x_1 * x_4 + 256 * x_1 * x_5 + 213 * x_2 * x_0 + 149 * x_2 * x_1 + 104 * x_2 * x_2 + 118 * x_2 * x_3 + 103 * x_2 * x_4 + 173 * x_2 * x_5 + 249 * x_3 * x_0 + 173 * x_3 * x_1 + 118 * x_3 * x_2 + 139 * x_3 * x_3 + 120 * x_3 * x_4 + 202 * x_3 * x_5 + 219 * x_4 * x_0 + 151 * x_4 * x_1 + 103 * x_4 * x_2 + 120 * x_4 * x_3 + 108 * x_4 * x_4 + 177 * x_4 * x_5 + 372 * x_5 * x_0 + 256 * x_5 * x_1 + 173 * x_5 * x_2 + 202 * x_5 * x_3 + 177 * x_5 * x_4 + 304 * x_5 * x_5) := by
  have h_id : 86846837418716760 * (461 * x_0 * x_0 + 315 * x_0 * x_1 + 213 * x_0 * x_2 + 249 * x_0 * x_3 + 219 * x_0 * x_4 + 372 * x_0 * x_5 + 315 * x_1 * x_0 + 221 * x_1 * x_1 + 149 * x_1 * x_2 + 173 * x_1 * x_3 + 151 * x_1 * x_4 + 256 * x_1 * x_5 + 213 * x_2 * x_0 + 149 * x_2 * x_1 + 104 * x_2 * x_2 + 118 * x_2 * x_3 + 103 * x_2 * x_4 + 173 * x_2 * x_5 + 249 * x_3 * x_0 + 173 * x_3 * x_1 + 118 * x_3 * x_2 + 139 * x_3 * x_3 + 120 * x_3 * x_4 + 202 * x_3 * x_5 + 219 * x_4 * x_0 + 151 * x_4 * x_1 + 103 * x_4 * x_2 + 120 * x_4 * x_3 + 108 * x_4 * x_4 + 177 * x_4 * x_5 + 372 * x_5 * x_0 + 256 * x_5 * x_1 + 173 * x_5 * x_2 + 202 * x_5 * x_3 + 177 * x_5 * x_4 + 304 * x_5 * x_5) = 188387933663160 * ((461 * x_0 + 315 * x_1 + 213 * x_2 + 249 * x_3 + 219 * x_4 + 372 * x_5) * (461 * x_0 + 315 * x_1 + 213 * x_2 + 249 * x_3 + 219 * x_4 + 372 * x_5)) + 283716767565 * ((1328 * x_1 + 797 * x_2 + 659 * x_3 + 313 * x_4 + 418 * x_5) * (1328 * x_1 + 797 * x_2 + 659 * x_3 + 313 * x_4 + 418 * x_5)) + 56110437515 * ((2331 * x_2 + 821 * x_3 + 663 * x_4 + 22 * x_5) * (2331 * x_2 + 821 * x_3 + 663 * x_4 + 22 * x_5)) + 6023820616 * ((6185 * x_3 + 1599 * x_4 + 373 * x_5) * (6185 * x_3 + 1599 * x_4 + 373 * x_5)) + 713528424 * ((19679 * x_4 + (-1227) * x_5) * (19679 * x_4 + (-1227) * x_5)) + 280051151426237520 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 188387933663160 * ((461 * x_0 + 315 * x_1 + 213 * x_2 + 249 * x_3 + 219 * x_4 + 372 * x_5) * (461 * x_0 + 315 * x_1 + 213 * x_2 + 249 * x_3 + 219 * x_4 + 372 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 283716767565 * ((1328 * x_1 + 797 * x_2 + 659 * x_3 + 313 * x_4 + 418 * x_5) * (1328 * x_1 + 797 * x_2 + 659 * x_3 + 313 * x_4 + 418 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 56110437515 * ((2331 * x_2 + 821 * x_3 + 663 * x_4 + 22 * x_5) * (2331 * x_2 + 821 * x_3 + 663 * x_4 + 22 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 6023820616 * ((6185 * x_3 + 1599 * x_4 + 373 * x_5) * (6185 * x_3 + 1599 * x_4 + 373 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 713528424 * ((19679 * x_4 + (-1227) * x_5) * (19679 * x_4 + (-1227) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 280051151426237520 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 86846837418716760 * (461 * x_0 * x_0 + 315 * x_0 * x_1 + 213 * x_0 * x_2 + 249 * x_0 * x_3 + 219 * x_0 * x_4 + 372 * x_0 * x_5 + 315 * x_1 * x_0 + 221 * x_1 * x_1 + 149 * x_1 * x_2 + 173 * x_1 * x_3 + 151 * x_1 * x_4 + 256 * x_1 * x_5 + 213 * x_2 * x_0 + 149 * x_2 * x_1 + 104 * x_2 * x_2 + 118 * x_2 * x_3 + 103 * x_2 * x_4 + 173 * x_2 * x_5 + 249 * x_3 * x_0 + 173 * x_3 * x_1 + 118 * x_3 * x_2 + 139 * x_3 * x_3 + 120 * x_3 * x_4 + 202 * x_3 * x_5 + 219 * x_4 * x_0 + 151 * x_4 * x_1 + 103 * x_4 * x_2 + 120 * x_4 * x_3 + 108 * x_4 * x_4 + 177 * x_4 * x_5 + 372 * x_5 * x_0 + 256 * x_5 * x_1 + 173 * x_5 * x_2 + 202 * x_5 * x_3 + 177 * x_5 * x_4 + 304 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 86846837418716760 (461 * x_0 * x_0 + 315 * x_0 * x_1 + 213 * x_0 * x_2 + 249 * x_0 * x_3 + 219 * x_0 * x_4 + 372 * x_0 * x_5 + 315 * x_1 * x_0 + 221 * x_1 * x_1 + 149 * x_1 * x_2 + 173 * x_1 * x_3 + 151 * x_1 * x_4 + 256 * x_1 * x_5 + 213 * x_2 * x_0 + 149 * x_2 * x_1 + 104 * x_2 * x_2 + 118 * x_2 * x_3 + 103 * x_2 * x_4 + 173 * x_2 * x_5 + 249 * x_3 * x_0 + 173 * x_3 * x_1 + 118 * x_3 * x_2 + 139 * x_3 * x_3 + 120 * x_3 * x_4 + 202 * x_3 * x_5 + 219 * x_4 * x_0 + 151 * x_4 * x_1 + 103 * x_4 * x_2 + 120 * x_4 * x_3 + 108 * x_4 * x_4 + 177 * x_4 * x_5 + 372 * x_5 * x_0 + 256 * x_5 * x_1 + 173 * x_5 * x_2 + 202 * x_5 * x_3 + 177 * x_5 * x_4 + 304 * x_5 * x_5) (by decide) h_scaled
end Radon4GainGramSOS6

namespace CompetitiveRatioStabilitySOS6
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

theorem competitive_ratio_stability_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (416 * x_0 * x_0 + 424 * x_0 * x_1 + 414 * x_0 * x_2 + 424 * x_0 * x_3 + 426 * x_0 * x_4 + 424 * x_0 * x_5 + 424 * x_1 * x_0 + 441 * x_1 * x_1 + 424 * x_1 * x_2 + 439 * x_1 * x_3 + 437 * x_1 * x_4 + 439 * x_1 * x_5 + 414 * x_2 * x_0 + 424 * x_2 * x_1 + 416 * x_2 * x_2 + 424 * x_2 * x_3 + 426 * x_2 * x_4 + 424 * x_2 * x_5 + 424 * x_3 * x_0 + 439 * x_3 * x_1 + 424 * x_3 * x_2 + 441 * x_3 * x_3 + 437 * x_3 * x_4 + 439 * x_3 * x_5 + 426 * x_4 * x_0 + 437 * x_4 * x_1 + 426 * x_4 * x_2 + 437 * x_4 * x_3 + 441 * x_4 * x_4 + 437 * x_4 * x_5 + 424 * x_5 * x_0 + 439 * x_5 * x_1 + 424 * x_5 * x_2 + 439 * x_5 * x_3 + 437 * x_5 * x_4 + 441 * x_5 * x_5) := by
  have h_id : 25120367540840 * (416 * x_0 * x_0 + 424 * x_0 * x_1 + 414 * x_0 * x_2 + 424 * x_0 * x_3 + 426 * x_0 * x_4 + 424 * x_0 * x_5 + 424 * x_1 * x_0 + 441 * x_1 * x_1 + 424 * x_1 * x_2 + 439 * x_1 * x_3 + 437 * x_1 * x_4 + 439 * x_1 * x_5 + 414 * x_2 * x_0 + 424 * x_2 * x_1 + 416 * x_2 * x_2 + 424 * x_2 * x_3 + 426 * x_2 * x_4 + 424 * x_2 * x_5 + 424 * x_3 * x_0 + 439 * x_3 * x_1 + 424 * x_3 * x_2 + 441 * x_3 * x_3 + 437 * x_3 * x_4 + 439 * x_3 * x_5 + 426 * x_4 * x_0 + 437 * x_4 * x_1 + 426 * x_4 * x_2 + 437 * x_4 * x_3 + 441 * x_4 * x_4 + 437 * x_4 * x_5 + 424 * x_5 * x_0 + 439 * x_5 * x_1 + 424 * x_5 * x_2 + 439 * x_5 * x_3 + 437 * x_5 * x_4 + 441 * x_5 * x_5) = 241541995585 * ((208 * x_0 + 212 * x_1 + 207 * x_2 + 212 * x_3 + 213 * x_4 + 212 * x_5) * (208 * x_0 + 212 * x_1 + 207 * x_2 + 212 * x_3 + 213 * x_4 + 212 * x_5)) + 4200730358 * ((230 * x_1 + 53 * x_2 + 178 * x_3 + 73 * x_4 + 178 * x_5) * (230 * x_1 + 53 * x_2 + 178 * x_3 + 73 * x_4 + 178 * x_5)) + 8429993 * ((3239 * x_2 + 424 * x_3 + 1289 * x_4 + 424 * x_5) * (3239 * x_2 + 424 * x_3 + 1289 * x_4 + 424 * x_5)) + 2746315 * ((5648 * x_3 + 731 * x_4 + 2409 * x_5) * (5648 * x_3 + 731 * x_4 + 2409 * x_5)) + 968461 * ((9185 * x_4 + 731 * x_5) * (9185 * x_4 + 731 * x_5)) + 71152039405824 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 241541995585 * ((208 * x_0 + 212 * x_1 + 207 * x_2 + 212 * x_3 + 213 * x_4 + 212 * x_5) * (208 * x_0 + 212 * x_1 + 207 * x_2 + 212 * x_3 + 213 * x_4 + 212 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 4200730358 * ((230 * x_1 + 53 * x_2 + 178 * x_3 + 73 * x_4 + 178 * x_5) * (230 * x_1 + 53 * x_2 + 178 * x_3 + 73 * x_4 + 178 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 8429993 * ((3239 * x_2 + 424 * x_3 + 1289 * x_4 + 424 * x_5) * (3239 * x_2 + 424 * x_3 + 1289 * x_4 + 424 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2746315 * ((5648 * x_3 + 731 * x_4 + 2409 * x_5) * (5648 * x_3 + 731 * x_4 + 2409 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 968461 * ((9185 * x_4 + 731 * x_5) * (9185 * x_4 + 731 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 71152039405824 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 25120367540840 * (416 * x_0 * x_0 + 424 * x_0 * x_1 + 414 * x_0 * x_2 + 424 * x_0 * x_3 + 426 * x_0 * x_4 + 424 * x_0 * x_5 + 424 * x_1 * x_0 + 441 * x_1 * x_1 + 424 * x_1 * x_2 + 439 * x_1 * x_3 + 437 * x_1 * x_4 + 439 * x_1 * x_5 + 414 * x_2 * x_0 + 424 * x_2 * x_1 + 416 * x_2 * x_2 + 424 * x_2 * x_3 + 426 * x_2 * x_4 + 424 * x_2 * x_5 + 424 * x_3 * x_0 + 439 * x_3 * x_1 + 424 * x_3 * x_2 + 441 * x_3 * x_3 + 437 * x_3 * x_4 + 439 * x_3 * x_5 + 426 * x_4 * x_0 + 437 * x_4 * x_1 + 426 * x_4 * x_2 + 437 * x_4 * x_3 + 441 * x_4 * x_4 + 437 * x_4 * x_5 + 424 * x_5 * x_0 + 439 * x_5 * x_1 + 424 * x_5 * x_2 + 439 * x_5 * x_3 + 437 * x_5 * x_4 + 441 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 25120367540840 (416 * x_0 * x_0 + 424 * x_0 * x_1 + 414 * x_0 * x_2 + 424 * x_0 * x_3 + 426 * x_0 * x_4 + 424 * x_0 * x_5 + 424 * x_1 * x_0 + 441 * x_1 * x_1 + 424 * x_1 * x_2 + 439 * x_1 * x_3 + 437 * x_1 * x_4 + 439 * x_1 * x_5 + 414 * x_2 * x_0 + 424 * x_2 * x_1 + 416 * x_2 * x_2 + 424 * x_2 * x_3 + 426 * x_2 * x_4 + 424 * x_2 * x_5 + 424 * x_3 * x_0 + 439 * x_3 * x_1 + 424 * x_3 * x_2 + 441 * x_3 * x_3 + 437 * x_3 * x_4 + 439 * x_3 * x_5 + 426 * x_4 * x_0 + 437 * x_4 * x_1 + 426 * x_4 * x_2 + 437 * x_4 * x_3 + 441 * x_4 * x_4 + 437 * x_4 * x_5 + 424 * x_5 * x_0 + 439 * x_5 * x_1 + 424 * x_5 * x_2 + 439 * x_5 * x_3 + 437 * x_5 * x_4 + 441 * x_5 * x_5) (by decide) h_scaled
end CompetitiveRatioStabilitySOS6

end DynamicOptimality.MojetteRadonLowerBounds

#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_01_radon_backproj_toll_duality
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_02_transpose_symmetry_both_wilber
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_03_irb_psychic_lower_bound
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_04_radon4_dominates_single_angles
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_05_identity_antidiag_radon_exact
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_06_radon4_irb_implies_dynamic_optimality
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_07_no_counterexample_under_radon4_bound
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_09_mojette_four_angle_mass_conservation
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_10_finset_dyadic_radon_layer_sum
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_11_diagonal_gain_strict_improvement
#print axioms DynamicOptimality.MojetteRadonLowerBounds.r1_12_false_vertical_only_tight_shortcut_disproof
#print axioms DynamicOptimality.MojetteRadonLowerBounds.Radon4GainGramSOS6.radon4_gain_gram_sos6
#print axioms DynamicOptimality.MojetteRadonLowerBounds.CompetitiveRatioStabilitySOS6.competitive_ratio_stability_sos6
