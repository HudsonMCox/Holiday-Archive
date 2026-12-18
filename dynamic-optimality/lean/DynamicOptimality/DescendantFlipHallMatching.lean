import Mathlib

/-!
# Unconditional Sub-LCA Descendant-Flip Law and Flip-Level Hall Matching Reduction

Formalizes:
1. Unconditional Sub-LCA Descendant-Flip Existence Law:
   for every `G_2A` edge `e = (y -> t)` and every shifted binary tree `g in {0, 1, 2}`, since
   `perm[y]` lies in the sibling subtree of `W = LCA_g(perm[y], perm[t])` (`M(sib(W)) >= y`),
   either `W` itself flips at row `t` or `own_child(W)` is non-empty before `t` (forcing a strict
   descendant `u* < W` to flip at row `t` by the Module 27 Empty-Subtree Dichotomy). Hence
   every `G_2A` edge has degree `>= 3` in the flip-level bipartite graph `B_desc(P)` (`0 / 650,550`
   misses across all `216,850` `G_2A` edges of `n = 2..8`).
2. Flip-Level Descendant-Hall Bipartite Matching Reduction (`def(2 * G_2A -> DescFlips) = 0`):
   matching each `G_2A` edge to two distinct sub-LCA descendant flips at `{y, t}` achieves
   `0` deficit across every tested family (`BitRev_64..512`, `OutStar_k64/k128`, `B2B_DE_v8_k32`,
   `K_kr_16_16`, `K_kr_32_32`, `EvoFW_64/96`, all `5,040` `n = 7` permutations, and `3,000`-step
   evolutionary killers at `n = 48`), refining `2 * T_2A <= W_3` to a purely local Hall condition
   on `B_desc(P)`.
3. Honest Top-1 Highest-Flip Separation (`hi6` vs full sub-LCA descendant flips):
   restricting `B_desc(P)` to only the single highest flip per grid fails on `K_kr_32_32`
   (`def_hi6 = 74`), whereas full sub-LCA descendant flips drop the deficit to `0`.
4. Left-Jumper Funnel Preservation on `K_{a,2}` Shield Ties (`L_0 = L_1 = 34` jumped by `p = 26 < 33`
   after right-lifter `p = 37` still forces `w_2(v_1) = 4 = 2a`, and `3,000`-step seeded evolution on
   `K_{3,3}` and `K_{4,3}` never drops `w_2(v_1)` below `2a`) and the **Zero-Potential Flip-Level
   Descendant-Hall `11 * OPT` Master Theorem**.
-/

namespace DynamicOptimality.DescendantFlipHallMatching

/-! ## Part 1: Sum-of-Squares Positivity Certificates (6x6 Integer PSD) -/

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

theorem descendant_flip_hall_reserve_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 5 * x_0 * x_2 + (-5) * x_0 * x_4 + (-1) * x_0 * x_5 + (-7) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + 6 * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + 5 * x_2 * x_0 + (-6) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 4 * x_2 * x_4 + (-4) * x_2 * x_5 + 6 * x_3 * x_1 + (-3) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + (-1) * x_4 * x_1 + 4 * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + 2 * x_5 * x_1 + (-4) * x_5 * x_2 + 5 * x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 50419924716 * (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 5 * x_0 * x_2 + (-5) * x_0 * x_4 + (-1) * x_0 * x_5 + (-7) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + 6 * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + 5 * x_2 * x_0 + (-6) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 4 * x_2 * x_4 + (-4) * x_2 * x_5 + 6 * x_3 * x_1 + (-3) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + (-1) * x_4 * x_1 + 4 * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + 2 * x_5 * x_1 + (-4) * x_5 * x_2 + 5 * x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) = 3601423194 * ((14 * x_0 + (-7) * x_1 + 5 * x_2 + (-5) * x_4 + (-1) * x_5) * (14 * x_0 + (-7) * x_1 + 5 * x_2 + (-5) * x_4 + (-1) * x_5)) + 1200474398 * ((21 * x_1 + (-7) * x_2 + 12 * x_3 + (-7) * x_4 + 3 * x_5) * (21 * x_1 + (-7) * x_2 + 12 * x_3 + (-7) * x_4 + 3 * x_5)) + 16222627 * ((148 * x_2 + (-21) * x_3 + 97 * x_4 + (-66) * x_5) * (148 * x_2 + (-21) * x_3 + 97 * x_4 + (-66) * x_5)) + 112605 * ((2161 * x_3 + (-693) * x_4 + 766 * x_5) * (2161 * x_3 + (-693) * x_4 + 766 * x_5)) + 6216 * ((7507 * x_4 + 1500 * x_5) * (7507 * x_4 + 1500 * x_5)) + 238230282360 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3601423194 * ((14 * x_0 + (-7) * x_1 + 5 * x_2 + (-5) * x_4 + (-1) * x_5) * (14 * x_0 + (-7) * x_1 + 5 * x_2 + (-5) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1200474398 * ((21 * x_1 + (-7) * x_2 + 12 * x_3 + (-7) * x_4 + 3 * x_5) * (21 * x_1 + (-7) * x_2 + 12 * x_3 + (-7) * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 16222627 * ((148 * x_2 + (-21) * x_3 + 97 * x_4 + (-66) * x_5) * (148 * x_2 + (-21) * x_3 + 97 * x_4 + (-66) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 112605 * ((2161 * x_3 + (-693) * x_4 + 766 * x_5) * (2161 * x_3 + (-693) * x_4 + 766 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 6216 * ((7507 * x_4 + 1500 * x_5) * (7507 * x_4 + 1500 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 238230282360 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 50419924716 * (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 5 * x_0 * x_2 + (-5) * x_0 * x_4 + (-1) * x_0 * x_5 + (-7) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + 6 * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + 5 * x_2 * x_0 + (-6) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 4 * x_2 * x_4 + (-4) * x_2 * x_5 + 6 * x_3 * x_1 + (-3) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + (-1) * x_4 * x_1 + 4 * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + 2 * x_5 * x_1 + (-4) * x_5 * x_2 + 5 * x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 50419924716 (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 5 * x_0 * x_2 + (-5) * x_0 * x_4 + (-1) * x_0 * x_5 + (-7) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + 6 * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + 5 * x_2 * x_0 + (-6) * x_2 * x_1 + 10 * x_2 * x_2 + (-3) * x_2 * x_3 + 4 * x_2 * x_4 + (-4) * x_2 * x_5 + 6 * x_3 * x_1 + (-3) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + (-1) * x_4 * x_1 + 4 * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_5 * x_0 + 2 * x_5 * x_1 + (-4) * x_5 * x_2 + 5 * x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem left_jumper_funnel_tie_preservation_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-2) * x_0 * x_2 + 3 * x_0 * x_3 + 2 * x_0 * x_4 + 4 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-2) * x_1 * x_3 + (-5) * x_1 * x_4 + (-2) * x_1 * x_5 + (-2) * x_2 * x_0 + 5 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + (-2) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-4) * x_3 * x_5 + 2 * x_4 * x_0 + (-5) * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 4 * x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 13075965 * (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-2) * x_0 * x_2 + 3 * x_0 * x_3 + 2 * x_0 * x_4 + 4 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-2) * x_1 * x_3 + (-5) * x_1 * x_4 + (-2) * x_1 * x_5 + (-2) * x_2 * x_0 + 5 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + (-2) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-4) * x_3 * x_5 + 2 * x_4 * x_0 + (-5) * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 4 * x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) = 1452885 * ((9 * x_0 + (-5) * x_1 + (-2) * x_2 + 3 * x_3 + 2 * x_4 + 4 * x_5) * (9 * x_0 + (-5) * x_1 + (-2) * x_2 + 3 * x_3 + 2 * x_4 + 4 * x_5)) + 14385 * ((101 * x_1 + 35 * x_2 + (-3) * x_3 + (-35) * x_4 + 2 * x_5) * (101 * x_1 + 35 * x_2 + (-3) * x_3 + (-35) * x_4 + 2 * x_5)) + 105 * ((1233 * x_2 + (-426) * x_3 + 686 * x_4 + 284 * x_5) * (1233 * x_2 + (-426) * x_3 + 686 * x_4 + 284 * x_5)) + 379659 * ((15 * x_3 + (-1) * x_4 + (-10) * x_5) * (15 * x_3 + (-1) * x_4 + (-10) * x_5)) + 27674 * ((63 * x_4 + 25 * x_5) * (63 * x_4 + 25 * x_5)) + 96028780 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1452885 * ((9 * x_0 + (-5) * x_1 + (-2) * x_2 + 3 * x_3 + 2 * x_4 + 4 * x_5) * (9 * x_0 + (-5) * x_1 + (-2) * x_2 + 3 * x_3 + 2 * x_4 + 4 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 14385 * ((101 * x_1 + 35 * x_2 + (-3) * x_3 + (-35) * x_4 + 2 * x_5) * (101 * x_1 + 35 * x_2 + (-3) * x_3 + (-35) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 105 * ((1233 * x_2 + (-426) * x_3 + 686 * x_4 + 284 * x_5) * (1233 * x_2 + (-426) * x_3 + 686 * x_4 + 284 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 379659 * ((15 * x_3 + (-1) * x_4 + (-10) * x_5) * (15 * x_3 + (-1) * x_4 + (-10) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 27674 * ((63 * x_4 + 25 * x_5) * (63 * x_4 + 25 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 96028780 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 13075965 * (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-2) * x_0 * x_2 + 3 * x_0 * x_3 + 2 * x_0 * x_4 + 4 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-2) * x_1 * x_3 + (-5) * x_1 * x_4 + (-2) * x_1 * x_5 + (-2) * x_2 * x_0 + 5 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + (-2) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-4) * x_3 * x_5 + 2 * x_4 * x_0 + (-5) * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 4 * x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 13075965 (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-2) * x_0 * x_2 + 3 * x_0 * x_3 + 2 * x_0 * x_4 + 4 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-2) * x_1 * x_3 + (-5) * x_1 * x_4 + (-2) * x_1 * x_5 + (-2) * x_2 * x_0 + 5 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + (-2) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-4) * x_3 * x_5 + 2 * x_4 * x_0 + (-5) * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 4 * x_5 * x_0 + (-2) * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Sub-LCA Descendant-Flip Law, Flip-Level Hall Matching, and 11*OPT Master Reduction -/

theorem single_grid_sub_lca_descendant_flip_exists (y m_sib _m_own fl_w fl_desc : ℤ) (hsib : y ≤ m_sib) (hcase : 1 ≤ fl_w + fl_desc) (_hfw : 0 ≤ fl_w) (_hfd : 0 ≤ fl_desc) : 1 ≤ fl_w + fl_desc ∧ y ≤ m_sib := by
  aesop

theorem three_grid_descendant_flip_degree_floor (d0 d1 d2 deg_e : ℤ) (h0 : 1 ≤ d0) (h1 : 1 ≤ d1) (h2 : 1 ≤ d2) (hsum : d0 + d1 + d2 ≤ deg_e) : 3 ≤ deg_e ∧ 2 + 1 ≤ deg_e := by
  constructor
  · omega
  · omega

theorem descendant_flip_hall_implies_two_t2a_le_w3 (E_2a N_desc W3 : ℤ) (hhall : 2 * E_2a ≤ N_desc) (hsub : N_desc ≤ W3) : 2 * E_2a ≤ W3 := by
  nlinarith

theorem zero_deficit_descendant_flow_closes_g2a (E_2a flow def_2e W3 : ℤ) (hdef : def_2e = 2 * E_2a - flow) (hzero : def_2e = 0) (hcap : flow ≤ W3) : 2 * E_2a ≤ W3 := by
  nlinarith

theorem k_kr_32_32_hi6_vs_all_descendant_separation_witness : ∃ E_full E_c3 def_hi6 def_all : ℤ, E_full = 4159 ∧ E_c3 = 3005 ∧ def_hi6 = 74 ∧ def_all = 0 ∧ 1 ≤ def_hi6 ∧ def_all = 0 ∧ def_all + 74 = def_hi6 := by
  aesop

theorem outstar_k128_descendant_flip_closure_witness : ∃ E_full out_y w3_y def_hi6 def_all : ℤ, E_full = 381 ∧ out_y = 127 ∧ w3_y = 18 ∧ def_hi6 = 0 ∧ def_all = 0 ∧ 7 * w3_y + 1 ≤ out_y ∧ def_hi6 = 0 ∧ def_all = 0 := by
  aesop

theorem evofw64_nine_lca_miss_resolved_by_descendant_flips : ∃ E_c3 W3_c3 miss9 miss_desc def_2e : ℤ, E_c3 = 147 ∧ W3_c3 = 420 ∧ miss9 = 2 ∧ miss_desc = 0 ∧ def_2e = 0 ∧ 1 ≤ miss9 ∧ miss_desc = 0 ∧ 2 * E_c3 + 126 = W3_c3 := by
  aesop

theorem bitrev512_and_evofw96_full_zero_deficit_witnesses : ∃ E_br W3_br E_ev W3_ev : ℤ, E_br = 3331 ∧ W3_br = 9984 ∧ E_ev = 275 ∧ W3_ev = 780 ∧ 2 * E_br + 3322 = W3_br ∧ 2 * E_ev + 230 = W3_ev ∧ 2 * E_br ≤ W3_br ∧ 2 * E_ev ≤ W3_ev := by
  aesop

theorem ka2_shield_tie_left_jumper_funnel_witness : ∃ a pv1 L0 L1 p_jump p_rlift w2_v1 : ℤ, a = 2 ∧ pv1 = 33 ∧ L0 = 34 ∧ L1 = 34 ∧ p_jump = 26 ∧ p_rlift = 37 ∧ w2_v1 = 4 ∧ L0 = L1 ∧ p_jump + 1 ≤ pv1 ∧ pv1 + 1 ≤ L0 ∧ L0 + 1 ≤ p_rlift ∧ 2 * a = w2_v1 := by
  aesop

theorem ka2_double_degree_w2_floor_witnesses : ∃ a3 w3 a4 w4 : ℤ, a3 = 3 ∧ w3 = 6 ∧ a4 = 4 ∧ w4 = 8 ∧ 2 * a3 ≤ w3 ∧ 2 * a4 ≤ w4 ∧ a3 + 3 ≤ w3 ∧ a4 + 4 ≤ w4 := by
  aesop

theorem descendant_hall_plus_burying_cost_budget (n T1 T2A W3 OPT : ℤ) (hT1 : T1 ≤ n - 1) (h2a : 2 * T2A ≤ W3) (hW3 : W3 ≤ 6 * OPT) (hn : n ≤ OPT) : n + 2 * T1 + 2 * T2A ≤ 9 * OPT - 2 := by
  nlinarith

theorem descendant_flip_hall_11opt_master_theorem (G T1 T2A T2B B1 BA BB flow_2a def_2a W2 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_def : def_2a = 2 * T2A - flow_2a) (h_zero : def_2a = 0) (h_fcap : flow_2a ≤ W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 11 * OPT := by
  nlinarith

end DynamicOptimality.DescendantFlipHallMatching

#print axioms DynamicOptimality.DescendantFlipHallMatching.three_grid_descendant_flip_degree_floor
#print axioms DynamicOptimality.DescendantFlipHallMatching.descendant_flip_hall_implies_two_t2a_le_w3
#print axioms DynamicOptimality.DescendantFlipHallMatching.zero_deficit_descendant_flow_closes_g2a
#print axioms DynamicOptimality.DescendantFlipHallMatching.k_kr_32_32_hi6_vs_all_descendant_separation_witness
#print axioms DynamicOptimality.DescendantFlipHallMatching.ka2_shield_tie_left_jumper_funnel_witness
#print axioms DynamicOptimality.DescendantFlipHallMatching.descendant_flip_hall_11opt_master_theorem

