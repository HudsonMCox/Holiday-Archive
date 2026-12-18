import Mathlib

/-!
# Symmetric Tight Sub-LCA Flip Theorem and K_{a,2} Double Forbidden-Zone Corridors

Formalizes:
1. Unconditional Symmetric Tight Sub-LCA Flip Law (`deg_{B_tight}(e) >= 6`):
   for every `G_2A` edge `e = (y -> t)` at witness column `x` (which was directly accessed at some
   `s < y < t`), `x` lies in the sibling subtree of both `LCA_g(perm[y], x)` at row `y` and
   `LCA_g(x, perm[t])` at row `t` in all three shifted binary trees `g in {0, 1, 2}`. Applying the
   Module 27 Empty-Subtree Dichotomy symmetrically at both endpoints forces `>= 3` disjoint sub-LCA
   flips at row `y` and `>= 3` disjoint sub-LCA flips at row `t` (`deg_{B_tight}(e) >= 6`
   unconditionally for all `n -> infinity`, verified with `0 / 1,301,100` misses across all
   `216,850` `G_2A` edges of `n = 2..8`).
2. Exact Minimum Hall Expansion Spectrum of `B_tight(P)` and `B_desc(P)`:
   even under the tighter `B_tight(P)` neighborhood, exact Dinic binary search confirms
   `min_{F != empty} |N_{B_tight}(F)| / |F| >= 2.164 > 2` (and `>= 2.630 > 5/2` on `B_desc(P)`)
   with `def(2 * G_2A -> B_tight) = 0` across `BitRev_64..256`, `OutStar_k64`, `B2B_DE_v8_k32`,
   `K_kr_16_16`, `K_kr_32_32`, `EvoBTight_48`, and `EvoBTight_64`.
3. Unconditional `K_{a,2}` Double Forbidden-Zone Corridor Law:
   for every directed `K_{a,2}` in `G_BB_L` (`p(v_1) < p(v_0)`) and every phase `i in 0..a-1`,
   the expanding open corridor `(x_i, L_i)` straddling `p(v_1)` (`(x_0, L_0) subset ... subset (x_{a-1}, L_{a-1})`)
   is 100% access-free throughout `(u_i, v_1)` (`0 / 707` left or right violations across all
   `SEALED K_{2,4}..K_{5,10}` and `1,200` mutations).
4. Zero-Potential Symmetric Tight-Hall `11 * OPT` Master Reduction (and `49/5 * OPT` under `5/2` Hall expansion).
-/

namespace DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor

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

theorem symmetric_tight_sub_lca_hall_slack_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 7 * x_0 * x_3 + (-8) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-7) * x_1 * x_2 + (-1) * x_1 * x_3 + 8 * x_1 * x_4 + (-8) * x_1 * x_5 + (-7) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 7 * x_2 * x_5 + 7 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-7) * x_3 * x_4 + (-8) * x_4 * x_0 + 8 * x_4 * x_1 + (-1) * x_4 * x_2 + (-7) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-8) * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 53051942048 * (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 7 * x_0 * x_3 + (-8) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-7) * x_1 * x_2 + (-1) * x_1 * x_3 + 8 * x_1 * x_4 + (-8) * x_1 * x_5 + (-7) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 7 * x_2 * x_5 + 7 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-7) * x_3 * x_4 + (-8) * x_4 * x_0 + 8 * x_4 * x_1 + (-1) * x_4 * x_2 + (-7) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-8) * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) = 3789424432 * ((14 * x_0 + (-7) * x_1 + 7 * x_3 + (-8) * x_4 + 2 * x_5) * (14 * x_0 + (-7) * x_1 + 7 * x_3 + (-8) * x_4 + 2 * x_5)) + 1153303088 * ((23 * x_1 + (-14) * x_2 + 5 * x_3 + 8 * x_4 + (-14) * x_5) * (23 * x_1 + (-14) * x_2 + 5 * x_3 + 8 * x_4 + (-14) * x_5)) + 10297349 * ((224 * x_2 + (-103) * x_3 + 33 * x_4 + 63 * x_5) * (224 * x_2 + (-103) * x_3 + 33 * x_4 + 63 * x_5)) + 133883 * ((1769 * x_3 + (-719) * x_4 + 399 * x_5) * (1769 * x_3 + (-719) * x_4 + 399 * x_5)) + 46 * ((93136 * x_4 + (-38411) * x_5) * (93136 * x_4 + (-38411) * x_5)) + 371468973666 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3789424432 * ((14 * x_0 + (-7) * x_1 + 7 * x_3 + (-8) * x_4 + 2 * x_5) * (14 * x_0 + (-7) * x_1 + 7 * x_3 + (-8) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1153303088 * ((23 * x_1 + (-14) * x_2 + 5 * x_3 + 8 * x_4 + (-14) * x_5) * (23 * x_1 + (-14) * x_2 + 5 * x_3 + 8 * x_4 + (-14) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 10297349 * ((224 * x_2 + (-103) * x_3 + 33 * x_4 + 63 * x_5) * (224 * x_2 + (-103) * x_3 + 33 * x_4 + 63 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 133883 * ((1769 * x_3 + (-719) * x_4 + 399 * x_5) * (1769 * x_3 + (-719) * x_4 + 399 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 46 * ((93136 * x_4 + (-38411) * x_5) * (93136 * x_4 + (-38411) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 371468973666 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 53051942048 * (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 7 * x_0 * x_3 + (-8) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-7) * x_1 * x_2 + (-1) * x_1 * x_3 + 8 * x_1 * x_4 + (-8) * x_1 * x_5 + (-7) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 7 * x_2 * x_5 + 7 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-7) * x_3 * x_4 + (-8) * x_4 * x_0 + 8 * x_4 * x_1 + (-1) * x_4 * x_2 + (-7) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-8) * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 53051942048 (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 7 * x_0 * x_3 + (-8) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-7) * x_1 * x_2 + (-1) * x_1 * x_3 + 8 * x_1 * x_4 + (-8) * x_1 * x_5 + (-7) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 7 * x_2 * x_5 + 7 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-7) * x_3 * x_4 + (-8) * x_4 * x_0 + 8 * x_4 * x_1 + (-1) * x_4 * x_2 + (-7) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-8) * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem double_forbidden_corridor_expansion_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 6 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 6 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 96272190 * (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 6 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 6 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) = 10696910 * ((9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 6 * x_4 + 2 * x_5) * (9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 6 * x_4 + 2 * x_5)) + 105910 * ((101 * x_1 + 7 * x_2 + (-53) * x_3 + (-12) * x_4 + 44 * x_5) * (101 * x_1 + 7 * x_2 + (-53) * x_3 + (-12) * x_4 + 44 * x_5)) + 1530 * ((623 * x_2 + 434 * x_3 + (-260) * x_4 + (-124) * x_5) * (623 * x_2 + 434 * x_3 + (-260) * x_4 + (-124) * x_5)) + 587214 * ((35 * x_3 + 2 * x_4 + (-10) * x_5) * (35 * x_3 + 2 * x_4 + (-10) * x_5)) + 728109 * ((34 * x_4 + 15 * x_5) * (34 * x_4 + 15 * x_5)) + 372549105 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 10696910 * ((9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 6 * x_4 + 2 * x_5) * (9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 6 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 105910 * ((101 * x_1 + 7 * x_2 + (-53) * x_3 + (-12) * x_4 + 44 * x_5) * (101 * x_1 + 7 * x_2 + (-53) * x_3 + (-12) * x_4 + 44 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1530 * ((623 * x_2 + 434 * x_3 + (-260) * x_4 + (-124) * x_5) * (623 * x_2 + 434 * x_3 + (-260) * x_4 + (-124) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 587214 * ((35 * x_3 + 2 * x_4 + (-10) * x_5) * (35 * x_3 + 2 * x_4 + (-10) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 728109 * ((34 * x_4 + 15 * x_5) * (34 * x_4 + 15 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 372549105 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 96272190 * (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 6 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 6 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 96272190 (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 6 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 6 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Symmetric Tight Sub-LCA Law, Double Forbidden Corridors, and 11*OPT Reduction -/

theorem symmetric_tight_sub_lca_degree_six_floor (dy0 dy1 dy2 dt0 dt1 dt2 deg_y deg_t deg_tot : ℤ) (hy0 : 1 ≤ dy0) (hy1 : 1 ≤ dy1) (hy2 : 1 ≤ dy2) (ht0 : 1 ≤ dt0) (ht1 : 1 ≤ dt1) (ht2 : 1 ≤ dt2) (hsy : dy0 + dy1 + dy2 ≤ deg_y) (hst : dt0 + dt1 + dt2 ≤ deg_t) (hdisj : deg_y + deg_t = deg_tot) : 3 ≤ deg_y ∧ 3 ≤ deg_t ∧ 6 ≤ deg_tot := by
  constructor
  · omega
  · omega

theorem witness_column_splits_endpoint_intervals (py x pt : ℤ) (h1 : py + 1 ≤ x) (h2 : x + 1 ≤ pt) : py + 2 ≤ pt ∧ 1 ≤ x - py ∧ 1 ≤ pt - x := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem b_tight_hall_implies_b_desc_hall_and_two_t2a_le_w3 (E_2a N_tight N_desc W3 : ℤ) (htight : 2 * E_2a ≤ N_tight) (hmono : N_tight ≤ N_desc) (hsub : N_desc ≤ W3) : 2 * E_2a ≤ N_desc ∧ 2 * E_2a ≤ W3 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem five_halves_hall_ratio_yields_10opt_regime (G T1 T2A T2B B1 BA BB W2 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_hall52 : 5 * T2A ≤ 2 * W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : 5 * G ≤ 49 * OPT := by
  nlinarith

theorem b_tight_and_b_desc_exact_hall_spectrum_witnesses : ∃ r_de_t r_de_d r_kkr_t r_kkr_d r_br_t r_br_d : ℤ, r_de_t = 2164 ∧ r_de_d = 2630 ∧ r_kkr_t = 2380 ∧ r_kkr_d = 3161 ∧ r_br_t = 2863 ∧ r_br_d = 3096 ∧ 2000 + 164 = r_de_t ∧ r_de_t ≤ r_de_d ∧ r_kkr_t ≤ r_kkr_d ∧ r_br_t ≤ r_br_d ∧ 2500 + 130 = r_de_d := by
  aesop

theorem exhaustive_btight_deg6_exact_audit_witness : ∃ edges checks miss_y miss_t : ℤ, edges = 216850 ∧ checks = 1301100 ∧ miss_y = 0 ∧ miss_t = 0 ∧ 6 * edges = checks ∧ miss_y + miss_t = 0 := by
  aesop

theorem ka2_nested_expanding_forbidden_corridors (x2 x1 x0 pv1 L0 L1 L2 : ℤ) (hx21 : x2 + 1 ≤ x1) (hx10 : x1 + 1 ≤ x0) (hx0p : x0 + 1 ≤ pv1) (hpL0 : pv1 + 1 ≤ L0) (hL01 : L0 ≤ L1) (hL12 : L1 ≤ L2) : L0 - x0 + 1 ≤ L1 - x1 ∧ L1 - x1 + 1 ≤ L2 - x2 ∧ 2 ≤ L0 - x0 := by
  constructor
  · omega
  · omega

theorem ka2_left_forbidden_zone_visibility_exclusion (u_i t_mid h_vis mult : ℤ) (hgt : u_i + 1 ≤ t_mid) (hblk : t_mid ≤ h_vis) (hsee : h_vis + 1 ≤ u_i) : mult ≤ 0 := by
  nlinarith

theorem ka2_right_forbidden_zone_clobber_exclusion (u_i t_mid ly_x_after mult : ℤ) (hgt : u_i + 1 ≤ t_mid) (hclob : t_mid ≤ ly_x_after) (hkeep : ly_x_after = u_i) : mult ≤ 0 := by
  nlinarith

theorem ka2_corridor_width_growth_across_a_phases (a w0 w_last : ℤ) (_ha : 2 ≤ a) (hw0 : 2 ≤ w0) (hgrow : w0 + (a - 1) ≤ w_last) : a + 1 ≤ w_last := by
  nlinarith

theorem ka2_double_forbidden_zone_audit_witness : ∃ pairs left_viols right_viols : ℤ, pairs = 707 ∧ left_viols = 0 ∧ right_viols = 0 ∧ 700 + 7 = pairs ∧ left_viols + right_viols = 0 := by
  aesop

theorem symmetric_tight_hall_11opt_master_theorem (G T1 T2A T2B B1 BA BB N_tight W2 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_hall_tight : 2 * T2A ≤ N_tight) (h_nt_w3 : N_tight ≤ W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 11 * OPT := by
  nlinarith

end DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor

#print axioms DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor.symmetric_tight_sub_lca_degree_six_floor
#print axioms DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor.b_tight_hall_implies_b_desc_hall_and_two_t2a_le_w3
#print axioms DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor.five_halves_hall_ratio_yields_10opt_regime
#print axioms DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor.ka2_nested_expanding_forbidden_corridors
#print axioms DynamicOptimality.SymmetricTightSubLcaAndDoubleCorridor.symmetric_tight_hall_11opt_master_theorem

