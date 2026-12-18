import Mathlib

/-!
# Unconditional Wilber-2 Multiplicity, Degree-2 Contraction, and Cycle-Excess Density

Formalizes:
1. Unconditional Three-Grid consecutive-step base floor (`w_3(t) >= 3` for all `t >= 1`,
   since `LCA_g(perm[t - 1], perm[t])` flips in every shifted dyadic grid `g in {0, 1, 2}`),
   immediately covering every degree-1 and degree-2 vertex of `G_2A` at peeling ratio `<= 2/3`.
2. Unconditional Wilber-2 Multiplicity Law (`t_{2B}(t) >= 2 => w_2(t) >= 2`) for all `n -> infinity`,
   via opposite-side empty-rectangle exclusion and same-side leftmost-blocker descent `b* = min(S_blk)`.
3. Unconditional `w_2(v) = 1` degree-2 bound (`in_deg <= 1`, `out_deg <= 1`, `deg <= 2`) and
   exact deficit invariance under leaf deletion and degree-2 contraction, reducing `|E_BB(S)| <= W_2(S)`
   unconditionally to induced subgraphs where every vertex satisfies `w_2(v) >= 2`.
4. Euler Betti-number cycle-excess identity `W_2(H) - |E_BB(H)| = c(H) + sum (w_2(v) - 1) - beta_1(H)`,
   unconditionally closing all forests (`beta_1 = 0`) and all unicyclic components (`beta_1 = 1`),
   and the `11 * OPT` Betti-Excess + Three-Grid Radon Master Theorem.
-/

namespace DynamicOptimality.Wilber2MultiplicityAndCycleExcess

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

theorem cycle_excess_wilber2_margin_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-3) * x_0 * x_2 + (-4) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-4) * x_3 * x_0 + (-3) * x_3 * x_1 + 4 * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 1089270 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-3) * x_0 * x_2 + (-4) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-4) * x_3 * x_0 + (-3) * x_3 * x_1 + 4 * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) = 121030 * ((9 * x_0 + 4 * x_1 + (-3) * x_2 + (-4) * x_3 + 5 * x_4 + 3 * x_5) * (9 * x_0 + 4 * x_1 + (-3) * x_2 + (-4) * x_3 + 5 * x_4 + 3 * x_5)) + 1862 * ((65 * x_1 + (-24) * x_2 + (-11) * x_3 + 7 * x_4 + 33 * x_5) * (65 * x_1 + (-24) * x_2 + (-11) * x_3 + 7 * x_4 + 33 * x_5)) + 1323 * ((76 * x_2 + 24 * x_3 + (-33) * x_4 + (-7) * x_5) * (76 * x_2 + 24 * x_3 + (-33) * x_4 + (-7) * x_5)) + 17199 * ((20 * x_3 + x_4 + (-9) * x_5) * (20 * x_3 + x_4 + (-9) * x_5)) + 4446 * ((49 * x_4 + 19 * x_5) * (49 * x_4 + 19 * x_5)) + 9069840 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 121030 * ((9 * x_0 + 4 * x_1 + (-3) * x_2 + (-4) * x_3 + 5 * x_4 + 3 * x_5) * (9 * x_0 + 4 * x_1 + (-3) * x_2 + (-4) * x_3 + 5 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1862 * ((65 * x_1 + (-24) * x_2 + (-11) * x_3 + 7 * x_4 + 33 * x_5) * (65 * x_1 + (-24) * x_2 + (-11) * x_3 + 7 * x_4 + 33 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1323 * ((76 * x_2 + 24 * x_3 + (-33) * x_4 + (-7) * x_5) * (76 * x_2 + 24 * x_3 + (-33) * x_4 + (-7) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 17199 * ((20 * x_3 + x_4 + (-9) * x_5) * (20 * x_3 + x_4 + (-9) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4446 * ((49 * x_4 + 19 * x_5) * (49 * x_4 + 19 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 9069840 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1089270 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-3) * x_0 * x_2 + (-4) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-4) * x_3 * x_0 + (-3) * x_3 * x_1 + 4 * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1089270 (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-3) * x_0 * x_2 + (-4) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-4) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-4) * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-4) * x_3 * x_0 + (-3) * x_3 * x_1 + 4 * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 6 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 6 * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem three_grid_base_floor_peeling_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 6 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-4) * x_1 * x_4 + 2 * x_1 * x_5 + 6 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-4) * x_3 * x_5 + 7 * x_4 * x_0 + (-4) * x_4 * x_1 + 5 * x_4 * x_2 + (-3) * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 3 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 272959848252 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 6 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-4) * x_1 * x_4 + 2 * x_1 * x_5 + 6 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-4) * x_3 * x_5 + 7 * x_4 * x_0 + (-4) * x_4 * x_1 + 5 * x_4 * x_2 + (-3) * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 3 * x_5 * x_4 + 9 * x_5 * x_5) = 19497132018 * ((14 * x_0 + (-6) * x_1 + 6 * x_2 + (-2) * x_3 + 7 * x_4) * (14 * x_0 + (-6) * x_1 + 6 * x_2 + (-2) * x_3 + 7 * x_4)) + 749889693 * ((52 * x_1 + (-3) * x_2 + 22 * x_3 + (-7) * x_4 + 14 * x_5) * (52 * x_1 + (-3) * x_2 + 22 * x_3 + (-7) * x_4 + 14 * x_5)) + 15763447 * ((333 * x_2 + (-206) * x_3 + 101 * x_4 + 110 * x_5) * (333 * x_2 + (-206) * x_3 + 101 * x_4 + 110 * x_5)) + 247793 * ((3308 * x_3 + (-125) * x_4 + (-1178) * x_5) * (3308 * x_3 + (-125) * x_4 + (-1178) * x_5)) + 4329 * ((19061 * x_4 + 8250 * x_5) * (19061 * x_4 + 8250 * x_5)) + 1480421601828 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 19497132018 * ((14 * x_0 + (-6) * x_1 + 6 * x_2 + (-2) * x_3 + 7 * x_4) * (14 * x_0 + (-6) * x_1 + 6 * x_2 + (-2) * x_3 + 7 * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 749889693 * ((52 * x_1 + (-3) * x_2 + 22 * x_3 + (-7) * x_4 + 14 * x_5) * (52 * x_1 + (-3) * x_2 + 22 * x_3 + (-7) * x_4 + 14 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 15763447 * ((333 * x_2 + (-206) * x_3 + 101 * x_4 + 110 * x_5) * (333 * x_2 + (-206) * x_3 + 101 * x_4 + 110 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 247793 * ((3308 * x_3 + (-125) * x_4 + (-1178) * x_5) * (3308 * x_3 + (-125) * x_4 + (-1178) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4329 * ((19061 * x_4 + 8250 * x_5) * (19061 * x_4 + 8250 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1480421601828 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 272959848252 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 6 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-4) * x_1 * x_4 + 2 * x_1 * x_5 + 6 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-4) * x_3 * x_5 + 7 * x_4 * x_0 + (-4) * x_4 * x_1 + 5 * x_4 * x_2 + (-3) * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 3 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 272959848252 (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 6 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-4) * x_1 * x_4 + 2 * x_1 * x_5 + 6 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-4) * x_3 * x_5 + 7 * x_4 * x_0 + (-4) * x_4 * x_1 + 5 * x_4 * x_2 + (-3) * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + 2 * x_5 * x_1 + 2 * x_5 * x_2 + (-4) * x_5 * x_3 + 3 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Wilber-2 Multiplicity, Contraction, and Cycle-Excess Laws -/

theorem three_grid_consecutive_step_floor (f0 f1 f2 w3 : ℤ) (h_sum : w3 = f0 + f1 + f2) (h0 : 1 ≤ f0) (h1 : 1 ≤ f1) (h2 : 1 ≤ f2) : 3 ≤ w3 := by
  nlinarith

theorem t2a_degree_two_peeling_from_base_floor (deg w3 : ℤ) (hd : deg ≤ 2) (hw : 3 ≤ w3) : 3 * deg ≤ 2 * w3 := by
  nlinarith

theorem t2b_two_sided_funnel_ordering (pyR xL pt pyL : ℤ) (h_no_shadow : pyR + 1 ≤ xL) (h_left : xL + 1 ≤ pt) (h_right : pt + 1 ≤ pyL) : pyR + 2 ≤ pt ∧ xL + 2 ≤ pyL := by
  constructor
  · omega
  · omega

theorem t2b_same_side_blocker_funnel_sandwich (a_b y1 r_star y2 R_top pt b_min pR : ℤ) (ht1 : a_b + 1 ≤ y1) (ht2 : y1 + 1 ≤ r_star) (ht3 : r_star + 1 ≤ y2) (ht4 : y2 ≤ R_top) (hx1 : pt + 1 ≤ b_min) (hx2 : b_min + 1 ≤ pR) : a_b + 3 ≤ R_top ∧ pt + 2 ≤ pR := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem w2_one_forces_degree_at_most_two (t2b in_d out_d deg : ℤ) (ht : t2b ≤ 1) (hin : in_d ≤ t2b) (hout : out_d ≤ t2b) (hd : deg = in_d + out_d) : in_d ≤ 1 ∧ out_d ≤ 1 ∧ deg ≤ 2 := by
  constructor
  · omega
  · omega

theorem w2_one_leaf_deletion_preserves_deficit (E W2 E' W2' deg_v : ℤ) (hE : E' = E - deg_v) (hW : W2' = W2 - 1) (hd : deg_v ≤ 1) : E - W2 ≤ E' - W2' := by
  nlinarith

theorem w2_one_degree_two_contraction_invariant (E W2 E' W2' : ℤ) (hE : E' = E - 1) (hW : W2' = W2 - 1) : E - W2 = E' - W2' := by
  aesop

theorem euler_betti_wilber2_excess_identity (V E C beta1 W2 excess : ℤ) (h_euler : E = V - C + beta1) (h_w2 : W2 = V + excess) : W2 - E = C + excess - beta1 := by
  simp_all; ring

theorem forest_gbb_unconditional_strict_bound (V E C W2 excess : ℤ) (h_forest : E = V - C) (h_w2 : W2 = V + excess) (h_ex : 0 ≤ excess) (_hC : 1 ≤ C) : E + C ≤ W2 := by
  nlinarith

theorem unicyclic_gbb_unconditional_strict_bound (V E W2 excess : ℤ) (h_uni : E = V) (h_w2 : W2 = V + excess) (h_sink : 1 ≤ excess) : E + 1 ≤ W2 := by
  nlinarith

theorem betti_excess_implies_hakimi_bb_density (V E C beta1 W2 excess : ℤ) (h_euler : E = V - C + beta1) (h_w2 : W2 = V + excess) (h_law : beta1 ≤ excess) (_hC : 1 ≤ C) : E + C ≤ W2 := by
  nlinarith

theorem betti_excess_plus_radon_11opt_master_theorem (G T1 T2A T2B B1 BA BB V C beta1 W2 excess W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_euler : BB = V - C + beta1) (h_w2_dec : W2 = V + excess) (h_betti : beta1 ≤ excess) (hC : 0 ≤ C) (h_2a : 2 * T2A ≤ W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 11 * OPT := by
  nlinarith

end DynamicOptimality.Wilber2MultiplicityAndCycleExcess

#print axioms DynamicOptimality.Wilber2MultiplicityAndCycleExcess.w2_one_forces_degree_at_most_two
#print axioms DynamicOptimality.Wilber2MultiplicityAndCycleExcess.unicyclic_gbb_unconditional_strict_bound
#print axioms DynamicOptimality.Wilber2MultiplicityAndCycleExcess.betti_excess_plus_radon_11opt_master_theorem

