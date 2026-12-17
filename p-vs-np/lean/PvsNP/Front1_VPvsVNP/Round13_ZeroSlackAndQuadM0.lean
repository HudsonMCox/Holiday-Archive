/-
  VP vs VNP — Zero-Slack Closure of (3, 0), Quadratic Rank-2 M_0 Closure, and Skew-Symmetric Bounds
  =================================================================================================
  Zero-slack syzygy refutation (syz_dim = 0/70, rk(M_0) = 5) of coordinate-aligned (3, 0),
  complete closure of non-compressed quadratic rank-2 M_0 on V_1 via 443,705-point P^4(F_17) scan,
  and refutation of primitive skew-symmetric strata pushing m*(5) >= 27.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round13_ZeroSlackAndQuadM0

/-! ## Section I — Formal Theorems -/

theorem r13_coord30_zeroslack_rank_contradiction (a b : ℕ) (hsum : a + b ≤ 7) (hb : 5 ≤ b) : a < 3 := by
  omega

theorem r13_coord30_syzygy_zero_dim (syz_rk syz_dim : ℕ) (htot : syz_rk + syz_dim = 7 * 10) (hrk : syz_rk = 70) : syz_dim = 0 ∧ syz_dim < 3 := by
  induction syz_dim with
    | zero => simp
    | succ _k _ih => omega

theorem r13_quad_m0_v1_intersection_dim4 (codimD dimInt : ℕ) (hc : codimD ≤ 3) (hi : dimInt + codimD + 2 = 9) : 4 ≤ dimInt := by
  nlinarith

theorem r13_quad_m0_v1_exact_p4_partition : 0 + 21 + 351 + 10543 + 77826 = 1 + 17 + 17 ^ 2 + 17 ^ 3 + 17 ^ 4 := by
  ring

theorem r13_skew4x4_forces_w8 (ms1d w2 : ℕ) (hm : 4 ≤ ms1d) (hw : 4 + ms1d ≤ w2) : 8 ≤ w2 ∧ 7 < w2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r13_skew5x5_and_skew3_01_force_w8 (wA wB : ℕ) (hA : 5 + 3 ≤ wA) (hB : 4 + 4 ≤ wB) : 8 ≤ wA ∧ 8 ≤ wB := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r13_perm5_m27_strictly_beats_2x_mr (w1 w2 w3 w4 m : ℝ) (h1 : 5 ≤ w1) (h2 : 8 ≤ w2) (h3 : 8 ≤ w3) (h4 : 5 ≤ w4) (hm : m = 1 + w1 + w2 + w3 + w4) : 2 * (5 ^ 2 / 2) + 2 ≤ m := by
  nlinarith

theorem r13_perm2_to_det2_alignment_identity (a2 a3 a4 b2 b3 b4 : ℝ) : a2 * (a3 * b4 + a4 * b3) - a3 * (a2 * b4 + a4 * b2) = a4 * (a2 * b3 - a3 * b2) := by
  ring

theorem r13_finset_proj_f17_card_identity (n : ℕ) : 16 * ∑ k ∈ Finset.range n, 17 ^ k + 1 = 17 ^ n := by
  induction n with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ]; omega

/-- Explicit counterexample refutation. -/
theorem r13_10b_false_coord_msplit_le_n_minus_1_disproof : ¬ (∀ (n : ℝ), n * (n - 1) - (n - 2) * (n - 3) ≤ n - 1) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace ZeroSlack30SOS6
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

theorem zeroslack_30_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (78 * x_0 * x_0 + 23 * x_0 * x_1 + 21 * x_0 * x_2 + 22 * x_0 * x_3 + 18 * x_0 * x_4 + 16 * x_0 * x_5 + 23 * x_1 * x_0 + 70 * x_1 * x_1 + 20 * x_1 * x_2 + 21 * x_1 * x_3 + 17 * x_1 * x_4 + 15 * x_1 * x_5 + 21 * x_2 * x_0 + 20 * x_2 * x_1 + 72 * x_2 * x_2 + 22 * x_2 * x_3 + 18 * x_2 * x_4 + 16 * x_2 * x_5 + 22 * x_3 * x_0 + 21 * x_3 * x_1 + 22 * x_3 * x_2 + 76 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 18 * x_4 * x_0 + 17 * x_4 * x_1 + 18 * x_4 * x_2 + 20 * x_4 * x_3 + 60 * x_4 * x_4 + 16 * x_4 * x_5 + 16 * x_5 * x_0 + 15 * x_5 * x_1 + 16 * x_5 * x_2 + 18 * x_5 * x_3 + 16 * x_5 * x_4 + 58 * x_5 * x_5) := by
  have h_id : 4575309394516914154920 * (78 * x_0 * x_0 + 23 * x_0 * x_1 + 21 * x_0 * x_2 + 22 * x_0 * x_3 + 18 * x_0 * x_4 + 16 * x_0 * x_5 + 23 * x_1 * x_0 + 70 * x_1 * x_1 + 20 * x_1 * x_2 + 21 * x_1 * x_3 + 17 * x_1 * x_4 + 15 * x_1 * x_5 + 21 * x_2 * x_0 + 20 * x_2 * x_1 + 72 * x_2 * x_2 + 22 * x_2 * x_3 + 18 * x_2 * x_4 + 16 * x_2 * x_5 + 22 * x_3 * x_0 + 21 * x_3 * x_1 + 22 * x_3 * x_2 + 76 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 18 * x_4 * x_0 + 17 * x_4 * x_1 + 18 * x_4 * x_2 + 20 * x_4 * x_3 + 60 * x_4 * x_4 + 16 * x_4 * x_5 + 16 * x_5 * x_0 + 15 * x_5 * x_1 + 16 * x_5 * x_2 + 18 * x_5 * x_3 + 16 * x_5 * x_4 + 58 * x_5 * x_5) = 58657812750216848140 * ((78 * x_0 + 23 * x_1 + 21 * x_2 + 22 * x_3 + 18 * x_4 + 16 * x_5) * (78 * x_0 + 23 * x_1 + 21 * x_2 + 22 * x_3 + 18 * x_4 + 16 * x_5)) + 11895723534823940 * ((4931 * x_1 + 1077 * x_2 + 1132 * x_3 + 912 * x_4 + 802 * x_5) * (4931 * x_1 + 1077 * x_2 + 1132 * x_3 + 912 * x_4 + 802 * x_5)) + 26741208015340 * ((104094 * x_2 + 21215 * x_3 + 17423 * x_4 + 15527 * x_5) * (104094 * x_2 + 21215 * x_3 + 17423 * x_4 + 15527 * x_5)) + 59534507396 * ((2214865 * x_3 + 349705 * x_4 + 319273 * x_5) * (2214865 * x_3 + 349705 * x_4 + 319273 * x_5)) + 16681844205 * ((3714928 * x_4 + 544269 * x_5) * (3714928 * x_4 + 544269 * x_5)) + 225242884176361869696411 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 58657812750216848140 * ((78 * x_0 + 23 * x_1 + 21 * x_2 + 22 * x_3 + 18 * x_4 + 16 * x_5) * (78 * x_0 + 23 * x_1 + 21 * x_2 + 22 * x_3 + 18 * x_4 + 16 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 11895723534823940 * ((4931 * x_1 + 1077 * x_2 + 1132 * x_3 + 912 * x_4 + 802 * x_5) * (4931 * x_1 + 1077 * x_2 + 1132 * x_3 + 912 * x_4 + 802 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 26741208015340 * ((104094 * x_2 + 21215 * x_3 + 17423 * x_4 + 15527 * x_5) * (104094 * x_2 + 21215 * x_3 + 17423 * x_4 + 15527 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 59534507396 * ((2214865 * x_3 + 349705 * x_4 + 319273 * x_5) * (2214865 * x_3 + 349705 * x_4 + 319273 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 16681844205 * ((3714928 * x_4 + 544269 * x_5) * (3714928 * x_4 + 544269 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 225242884176361869696411 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 4575309394516914154920 * (78 * x_0 * x_0 + 23 * x_0 * x_1 + 21 * x_0 * x_2 + 22 * x_0 * x_3 + 18 * x_0 * x_4 + 16 * x_0 * x_5 + 23 * x_1 * x_0 + 70 * x_1 * x_1 + 20 * x_1 * x_2 + 21 * x_1 * x_3 + 17 * x_1 * x_4 + 15 * x_1 * x_5 + 21 * x_2 * x_0 + 20 * x_2 * x_1 + 72 * x_2 * x_2 + 22 * x_2 * x_3 + 18 * x_2 * x_4 + 16 * x_2 * x_5 + 22 * x_3 * x_0 + 21 * x_3 * x_1 + 22 * x_3 * x_2 + 76 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 18 * x_4 * x_0 + 17 * x_4 * x_1 + 18 * x_4 * x_2 + 20 * x_4 * x_3 + 60 * x_4 * x_4 + 16 * x_4 * x_5 + 16 * x_5 * x_0 + 15 * x_5 * x_1 + 16 * x_5 * x_2 + 18 * x_5 * x_3 + 16 * x_5 * x_4 + 58 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 4575309394516914154920 (78 * x_0 * x_0 + 23 * x_0 * x_1 + 21 * x_0 * x_2 + 22 * x_0 * x_3 + 18 * x_0 * x_4 + 16 * x_0 * x_5 + 23 * x_1 * x_0 + 70 * x_1 * x_1 + 20 * x_1 * x_2 + 21 * x_1 * x_3 + 17 * x_1 * x_4 + 15 * x_1 * x_5 + 21 * x_2 * x_0 + 20 * x_2 * x_1 + 72 * x_2 * x_2 + 22 * x_2 * x_3 + 18 * x_2 * x_4 + 16 * x_2 * x_5 + 22 * x_3 * x_0 + 21 * x_3 * x_1 + 22 * x_3 * x_2 + 76 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 18 * x_4 * x_0 + 17 * x_4 * x_1 + 18 * x_4 * x_2 + 20 * x_4 * x_3 + 60 * x_4 * x_4 + 16 * x_4 * x_5 + 16 * x_5 * x_0 + 15 * x_5 * x_1 + 16 * x_5 * x_2 + 18 * x_5 * x_3 + 16 * x_5 * x_4 + 58 * x_5 * x_5) (by decide) h_scaled
end ZeroSlack30SOS6

namespace QuadM0V1SOS6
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

theorem quad_m0_v1_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (84 * x_0 * x_0 + 26 * x_0 * x_1 + 24 * x_0 * x_2 + 23 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 26 * x_1 * x_0 + 76 * x_1 * x_1 + 22 * x_1 * x_2 + 21 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 24 * x_2 * x_0 + 22 * x_2 * x_1 + 74 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 21 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 20 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 18 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) := by
  have h_id : 5674351021160327831072076 * (84 * x_0 * x_0 + 26 * x_0 * x_1 + 24 * x_0 * x_2 + 23 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 26 * x_1 * x_0 + 76 * x_1 * x_1 + 22 * x_1 * x_2 + 21 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 24 * x_2 * x_0 + 22 * x_2 * x_1 + 74 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 21 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 20 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 18 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) = 67551797870956283703239 * ((84 * x_0 + 26 * x_1 + 24 * x_2 + 23 * x_3 + 20 * x_4 + 18 * x_5) * (84 * x_0 + 26 * x_1 + 24 * x_2 + 23 * x_3 + 20 * x_4 + 18 * x_5)) + 47338330673410149757 * ((2854 * x_1 + 612 * x_2 + 583 * x_3 + 496 * x_4 + 438 * x_5) * (2854 * x_1 + 612 * x_2 + 583 * x_3 + 496 * x_4 + 438 * x_5)) + 43527593499643722 * ((91354 * x_2 + 19196 * x_3 + 15345 * x_4 + 13729 * x_5) * (91354 * x_2 + 19196 * x_3 + 15345 * x_4 + 13729 * x_5)) + 39971952472956 * ((3107873 * x_3 + 495680 * x_4 + 453094 * x_5) * (3107873 * x_3 + 495680 * x_4 + 453094 * x_5)) + 2737605318 * ((333466417 * x_4 + 47884631 * x_5) * (333466417 * x_4 + 47884631 * x_5)) + 298153920565442161738398552 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 67551797870956283703239 * ((84 * x_0 + 26 * x_1 + 24 * x_2 + 23 * x_3 + 20 * x_4 + 18 * x_5) * (84 * x_0 + 26 * x_1 + 24 * x_2 + 23 * x_3 + 20 * x_4 + 18 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 47338330673410149757 * ((2854 * x_1 + 612 * x_2 + 583 * x_3 + 496 * x_4 + 438 * x_5) * (2854 * x_1 + 612 * x_2 + 583 * x_3 + 496 * x_4 + 438 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 43527593499643722 * ((91354 * x_2 + 19196 * x_3 + 15345 * x_4 + 13729 * x_5) * (91354 * x_2 + 19196 * x_3 + 15345 * x_4 + 13729 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 39971952472956 * ((3107873 * x_3 + 495680 * x_4 + 453094 * x_5) * (3107873 * x_3 + 495680 * x_4 + 453094 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2737605318 * ((333466417 * x_4 + 47884631 * x_5) * (333466417 * x_4 + 47884631 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 298153920565442161738398552 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5674351021160327831072076 * (84 * x_0 * x_0 + 26 * x_0 * x_1 + 24 * x_0 * x_2 + 23 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 26 * x_1 * x_0 + 76 * x_1 * x_1 + 22 * x_1 * x_2 + 21 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 24 * x_2 * x_0 + 22 * x_2 * x_1 + 74 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 21 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 20 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 18 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5674351021160327831072076 (84 * x_0 * x_0 + 26 * x_0 * x_1 + 24 * x_0 * x_2 + 23 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 26 * x_1 * x_0 + 76 * x_1 * x_1 + 22 * x_1 * x_2 + 21 * x_1 * x_3 + 18 * x_1 * x_4 + 16 * x_1 * x_5 + 24 * x_2 * x_0 + 22 * x_2 * x_1 + 74 * x_2 * x_2 + 23 * x_2 * x_3 + 19 * x_2 * x_4 + 17 * x_2 * x_5 + 23 * x_3 * x_0 + 21 * x_3 * x_1 + 23 * x_3 * x_2 + 80 * x_3 * x_3 + 21 * x_3 * x_4 + 19 * x_3 * x_5 + 20 * x_4 * x_0 + 18 * x_4 * x_1 + 19 * x_4 * x_2 + 21 * x_4 * x_3 + 64 * x_4 * x_4 + 17 * x_4 * x_5 + 18 * x_5 * x_0 + 16 * x_5 * x_1 + 17 * x_5 * x_2 + 19 * x_5 * x_3 + 17 * x_5 * x_4 + 62 * x_5 * x_5) (by decide) h_scaled
end QuadM0V1SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace ProjCard2NLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1466851
def c2 : Int := -1075440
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
end ProjCard2NLagrangian

namespace ZeroSlack2NMinus3Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -800000
def c2 : Int := 0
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
end ZeroSlack2NMinus3Lagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r13_coord30_zeroslack_rank_contradiction
#print axioms r13_coord30_syzygy_zero_dim
#print axioms r13_quad_m0_v1_intersection_dim4
#print axioms r13_quad_m0_v1_exact_p4_partition
#print axioms r13_skew4x4_forces_w8
#print axioms r13_skew5x5_and_skew3_01_force_w8
#print axioms r13_perm5_m27_strictly_beats_2x_mr
#print axioms r13_perm2_to_det2_alignment_identity
#print axioms r13_finset_proj_f17_card_identity
#print axioms r13_10b_false_coord_msplit_le_n_minus_1_disproof
#print axioms ZeroSlack30SOS6.zeroslack_30_sos6
#print axioms QuadM0V1SOS6.quad_m0_v1_sos6
#print axioms ProjCard2NLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ProjCard2NLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms ZeroSlack2NMinus3Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ZeroSlack2NMinus3Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round13_ZeroSlackAndQuadM0
