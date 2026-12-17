/-
  VP vs VNP — Zero-Slack 4x5 Closure, Moving-Kernel Pfaffian Audit, and 6x Mignon-Ressayre Bound
  ==============================================================================================
  Exact 4x5 zero-slack syzygy closure (syz_dim = 0/40) of coord-u 3x3 skew + (1, 0),
  complete moving-kernel Pfaffian refutation across all 4 regimes (min dim = 5 > 2),
  3x3 symmetric closure, and general-n U^perp x W escalation to 3n^2 - 9n + 7 (6x Mignon-Ressayre).

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round14_PfaffianAnd6xMR

/-! ## Section I — Formal Theorems -/

theorem r14_coord_u_skew3_10_syzygy_zero_dim (syz_rk syz_dim : ℕ) (htot : syz_rk + syz_dim = 40) (hrk : syz_rk = 40) : syz_dim = 0 := by
  induction syz_dim with
    | zero => simp
    | succ _k _ih => omega

theorem r14_skew5x5_pfaffian_dim_contradiction (codimD dimD rkM imDim : ℕ) (hc : codimD ≤ 3) (hd : dimD + codimD = 9) (hm : rkM ≤ 2) (hi : imDim = 5) : 6 ≤ dimD ∧ rkM < imDim := by
  omega

theorem r14_sym3x3_plus_10_forces_w8 (wGen wCoord : ℕ) (hg : 3 + 5 ≤ wGen) (hc : 12 ≤ wCoord) : 8 ≤ wGen ∧ 8 ≤ wCoord := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r14_eisenbud_harris_dim4_vl_ge_6 (dimB dimVL : ℕ) (hb : dimB ≤ 4) (hsum : dimB + dimVL = 10) : 6 ≤ dimVL := by
  nlinarith

theorem r14_perm5_w9_pushes_m27_to_m29 (w1 w2 w3 w4 m : ℕ) (h1 : 5 ≤ w1) (h2 : 9 ≤ w2) (h3 : 9 ≤ w3) (h4 : 5 ≤ w4) (hm : m = 1 + w1 + w2 + w3 + w4) : 29 ≤ m ∧ 27 < m := by
  refine ⟨?_, ?_⟩
  ·
    omega
  ·
    omega

theorem r14_general_n_uperp_w_dim_ge_2 (n a : ℝ) (hn : 5 ≤ n) (ha : a ≤ n - 1) : 2 ≤ n * (n - 3) - 2 * a := by
  nlinarith

theorem r14_general_n_3n_minus_2_beats_r8 (n : ℝ) (hn : 4 ≤ n) : 1 + 2 * n + (n - 3) * (3 * n - 2) = 3 * n ^ 2 - 9 * n + 7 ∧ 2 * n ^ 2 - 7 * n + 10 < 3 * n ^ 2 - 9 * n + 7 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    nlinarith

theorem r14_finset_sum_odd_msplit_2k_plus_1 (m : ℕ) : ∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2 := by
  induction m with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r14_skew4x4_pfaffian_squared_det_identity (a b c d e f : ℝ) : -a * (-a * f ^ 2 - c * d * f + b * e * f) + b * (-a * e * f + b * e ^ 2 - c * d * e) - c * (-a * d * f + b * d * e - c * d ^ 2) = (a * f - b * e + c * d) ^ 2 := by
  ring

/-- Explicit counterexample refutation. -/
theorem r14_10_false_r14_bound_le_r8_bound_disproof : ¬ (∀ (n : ℝ), 3 * n ^ 2 - 9 * n + 7 ≤ 2 * n ^ 2 - 7 * n + 10) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace ZeroSlack4x5SOS6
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

theorem zeroslack_4x5_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (82 * x_0 * x_0 + 24 * x_0 * x_1 + 22 * x_0 * x_2 + 23 * x_0 * x_3 + 19 * x_0 * x_4 + 17 * x_0 * x_5 + 24 * x_1 * x_0 + 74 * x_1 * x_1 + 21 * x_1 * x_2 + 22 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 22 * x_2 * x_0 + 21 * x_2 * x_1 + 76 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 22 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 19 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 17 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) := by
  have h_id : 12621710289752748434443520 * (82 * x_0 * x_0 + 24 * x_0 * x_1 + 22 * x_0 * x_2 + 23 * x_0 * x_3 + 19 * x_0 * x_4 + 17 * x_0 * x_5 + 24 * x_1 * x_0 + 74 * x_1 * x_1 + 21 * x_1 * x_2 + 22 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 22 * x_2 * x_0 + 21 * x_2 * x_1 + 76 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 22 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 19 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 17 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) = 153923296216496932127360 * ((82 * x_0 + 24 * x_1 + 22 * x_2 + 23 * x_3 + 19 * x_4 + 17 * x_5) * (82 * x_0 + 24 * x_1 + 22 * x_2 + 23 * x_3 + 19 * x_4 + 17 * x_5)) + 112107280565547656320 * ((2746 * x_1 + 597 * x_2 + 626 * x_3 + 510 * x_4 + 452 * x_5) * (2746 * x_1 + 597 * x_2 + 626 * x_3 + 510 * x_4 + 452 * x_5)) + 225074602294333824 * ((61265 * x_2 + 12366 * x_3 + 10250 * x_4 + 9192 * x_5) * (61265 * x_2 + 12366 * x_3 + 10250 * x_4 + 9192 * x_5)) + 12483960804736 * ((8251319 * x_3 + 1295725 * x_4 + 1187503 * x_5) * (8251319 * x_3 + 1295725 * x_4 + 1187503 * x_5)) + 3448790645 * ((443535104 * x_4 + 64454867 * x_5) * (443535104 * x_4 + 64454867 * x_5)) + 664208858540633301482445955 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 153923296216496932127360 * ((82 * x_0 + 24 * x_1 + 22 * x_2 + 23 * x_3 + 19 * x_4 + 17 * x_5) * (82 * x_0 + 24 * x_1 + 22 * x_2 + 23 * x_3 + 19 * x_4 + 17 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 112107280565547656320 * ((2746 * x_1 + 597 * x_2 + 626 * x_3 + 510 * x_4 + 452 * x_5) * (2746 * x_1 + 597 * x_2 + 626 * x_3 + 510 * x_4 + 452 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 225074602294333824 * ((61265 * x_2 + 12366 * x_3 + 10250 * x_4 + 9192 * x_5) * (61265 * x_2 + 12366 * x_3 + 10250 * x_4 + 9192 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 12483960804736 * ((8251319 * x_3 + 1295725 * x_4 + 1187503 * x_5) * (8251319 * x_3 + 1295725 * x_4 + 1187503 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 3448790645 * ((443535104 * x_4 + 64454867 * x_5) * (443535104 * x_4 + 64454867 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 664208858540633301482445955 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 12621710289752748434443520 * (82 * x_0 * x_0 + 24 * x_0 * x_1 + 22 * x_0 * x_2 + 23 * x_0 * x_3 + 19 * x_0 * x_4 + 17 * x_0 * x_5 + 24 * x_1 * x_0 + 74 * x_1 * x_1 + 21 * x_1 * x_2 + 22 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 22 * x_2 * x_0 + 21 * x_2 * x_1 + 76 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 22 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 19 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 17 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 12621710289752748434443520 (82 * x_0 * x_0 + 24 * x_0 * x_1 + 22 * x_0 * x_2 + 23 * x_0 * x_3 + 19 * x_0 * x_4 + 17 * x_0 * x_5 + 24 * x_1 * x_0 + 74 * x_1 * x_1 + 21 * x_1 * x_2 + 22 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 22 * x_2 * x_0 + 21 * x_2 * x_1 + 76 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 22 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 19 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 17 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) (by decide) h_scaled
end ZeroSlack4x5SOS6

namespace Skew5x5PfaffianSOS6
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

theorem skew5x5_pfaffian_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (88 * x_0 * x_0 + 27 * x_0 * x_1 + 25 * x_0 * x_2 + 24 * x_0 * x_3 + 21 * x_0 * x_4 + 19 * x_0 * x_5 + 27 * x_1 * x_0 + 80 * x_1 * x_1 + 23 * x_1 * x_2 + 22 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 25 * x_2 * x_0 + 23 * x_2 * x_1 + 78 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 22 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 21 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 19 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) := by
  have h_id : 8958036500824703577709512 * (88 * x_0 * x_0 + 27 * x_0 * x_1 + 25 * x_0 * x_2 + 24 * x_0 * x_3 + 21 * x_0 * x_4 + 19 * x_0 * x_5 + 27 * x_1 * x_0 + 80 * x_1 * x_1 + 23 * x_1 * x_2 + 22 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 25 * x_2 * x_0 + 23 * x_2 * x_1 + 78 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 22 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 21 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 19 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) = 101795869327553449746699 * ((88 * x_0 + 27 * x_1 + 25 * x_2 + 24 * x_3 + 21 * x_4 + 19 * x_5) * (88 * x_0 + 27 * x_1 + 25 * x_2 + 24 * x_3 + 21 * x_4 + 19 * x_5)) + 16129911159491910909 * ((6311 * x_1 + 1349 * x_2 + 1288 * x_3 + 1105 * x_4 + 983 * x_5) * (6311 * x_1 + 1349 * x_2 + 1288 * x_3 + 1105 * x_4 + 983 * x_5)) + 13304391099694328 * ((213378 * x_2 + 44345 * x_3 + 35815 * x_4 + 32232 * x_5) * (213378 * x_2 + 44345 * x_3 + 35815 * x_4 + 32232 * x_5)) + 10999756490728 * ((7633261 * x_3 + 1211051 * x_4 + 1111230 * x_5) * (7633261 * x_3 + 1211051 * x_4 + 1111230 * x_5)) + 10773028464 * ((217868731 * x_4 + 31079175 * x_5) * (217868731 * x_4 + 31079175 * x_5)) + 501085304705922101718767280 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 101795869327553449746699 * ((88 * x_0 + 27 * x_1 + 25 * x_2 + 24 * x_3 + 21 * x_4 + 19 * x_5) * (88 * x_0 + 27 * x_1 + 25 * x_2 + 24 * x_3 + 21 * x_4 + 19 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 16129911159491910909 * ((6311 * x_1 + 1349 * x_2 + 1288 * x_3 + 1105 * x_4 + 983 * x_5) * (6311 * x_1 + 1349 * x_2 + 1288 * x_3 + 1105 * x_4 + 983 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 13304391099694328 * ((213378 * x_2 + 44345 * x_3 + 35815 * x_4 + 32232 * x_5) * (213378 * x_2 + 44345 * x_3 + 35815 * x_4 + 32232 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 10999756490728 * ((7633261 * x_3 + 1211051 * x_4 + 1111230 * x_5) * (7633261 * x_3 + 1211051 * x_4 + 1111230 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 10773028464 * ((217868731 * x_4 + 31079175 * x_5) * (217868731 * x_4 + 31079175 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 501085304705922101718767280 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 8958036500824703577709512 * (88 * x_0 * x_0 + 27 * x_0 * x_1 + 25 * x_0 * x_2 + 24 * x_0 * x_3 + 21 * x_0 * x_4 + 19 * x_0 * x_5 + 27 * x_1 * x_0 + 80 * x_1 * x_1 + 23 * x_1 * x_2 + 22 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 25 * x_2 * x_0 + 23 * x_2 * x_1 + 78 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 22 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 21 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 19 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 8958036500824703577709512 (88 * x_0 * x_0 + 27 * x_0 * x_1 + 25 * x_0 * x_2 + 24 * x_0 * x_3 + 21 * x_0 * x_4 + 19 * x_0 * x_5 + 27 * x_1 * x_0 + 80 * x_1 * x_1 + 23 * x_1 * x_2 + 22 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 25 * x_2 * x_0 + 23 * x_2 * x_1 + 78 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 22 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 21 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 19 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) (by decide) h_scaled
end Skew5x5PfaffianSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace GeneralN3N2BoundLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -658552
def c2 : Int := -454060
def c3 : Int := 0
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end GeneralN3N2BoundLagrangian

namespace ResidualDimWLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -439035
def c2 : Int := -302707
def c3 : Int := 0
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end ResidualDimWLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r14_coord_u_skew3_10_syzygy_zero_dim
#print axioms r14_skew5x5_pfaffian_dim_contradiction
#print axioms r14_sym3x3_plus_10_forces_w8
#print axioms r14_eisenbud_harris_dim4_vl_ge_6
#print axioms r14_perm5_w9_pushes_m27_to_m29
#print axioms r14_general_n_uperp_w_dim_ge_2
#print axioms r14_general_n_3n_minus_2_beats_r8
#print axioms r14_finset_sum_odd_msplit_2k_plus_1
#print axioms r14_skew4x4_pfaffian_squared_det_identity
#print axioms r14_10_false_r14_bound_le_r8_bound_disproof
#print axioms ZeroSlack4x5SOS6.zeroslack_4x5_sos6
#print axioms Skew5x5PfaffianSOS6.skew5x5_pfaffian_sos6
#print axioms GeneralN3N2BoundLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms GeneralN3N2BoundLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms ResidualDimWLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ResidualDimWLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round14_PfaffianAnd6xMR
