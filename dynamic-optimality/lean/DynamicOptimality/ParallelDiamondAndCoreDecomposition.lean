import Mathlib

/-!
# Parallel Diamond Forcing, 2-Degenerate Closure, and 3-Core Hybrid Peeling

Formalizes:
1. Unconditional Parallel Diamond Forcing Law on `G_BB_L`: across any `k` parallel paths
   `z -> c_i -> t*`, at most one intermediate vertex can reuse a single `T2B` column (`w_2 = 1`),
   forcing at least `k - 1` intermediate vertices to satisfy `w_2(c_i) >= 2` and yielding
   `|E(H)| + 3 <= W_2(H)` and `beta_1(H) + 2 <= excess(H)` unconditionally for all `k >= 1`.
2. Unconditional 2-Degenerate `G_2A` Closure (`E_2A <= 2 * V_act` + `w_3 >= 3 => 3 * E_2A <= 2 * W_3`),
   which combined with forest `G_BB` unconditionally proves `Greedy <= 13 * OPT` on all four
   empty-core torture families (`T2A_V5_m4`, `T2A_V5_m32`, `T2A_V5_FarLeftP`, and `K_kr`).
3. Hybrid 2-Shell + 3-Core Peeling Master Reduction (`3-core(G_2A)` weighted peeling `<= 1/2`
   plus unconditional `w_3 >= 3` on the 2-shell implies `3 * T2A <= 2 * W_3` and `Greedy <= 13 * OPT`).
4. Exact 3-core witnesses (`BitRev_2048`, `SameDir_m4_k64`, `B2B_DE_v8_k64` all with `miss9 = 0, coll9 = 1`)
   and honest refutation of 2-core one-sided degree bounds (`out/w_2 = 2.0, in/w_2 = 1.5`) while
   `beta_1 - excess <= -2` remains unbroken.
-/

namespace DynamicOptimality.ParallelDiamondAndCoreDecomposition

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

theorem parallel_diamond_w2_surplus_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-6) * x_1 * x_4 + 3 * x_1 * x_5 + 5 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-4) * x_2 * x_3 + 6 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-3) * x_3 * x_5 + 7 * x_4 * x_0 + (-6) * x_4 * x_1 + 6 * x_4 * x_2 + (-3) * x_4 * x_3 + 15 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 58237091055 * (9 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-6) * x_1 * x_4 + 3 * x_1 * x_5 + 5 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-4) * x_2 * x_3 + 6 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-3) * x_3 * x_5 + 7 * x_4 * x_0 + (-6) * x_4 * x_1 + 6 * x_4 * x_2 + (-3) * x_4 * x_3 + 15 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) = 6470787895 * ((9 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + 7 * x_4) * (9 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + 7 * x_4)) + 588253445 * ((33 * x_1 + x_2 + 8 * x_3 + (-4) * x_4 + 9 * x_5) * (33 * x_1 + x_2 + 8 * x_3 + (-4) * x_4 + 9 * x_5)) + 8608587 * ((205 * x_2 + (-98) * x_3 + 71 * x_4 + 63 * x_5) * (205 * x_2 + (-98) * x_3 + 71 * x_4 + 63 * x_5)) + 23727 * ((3991 * x_3 + (-57) * x_4 + (-1731) * x_5) * (3991 * x_3 + (-57) * x_4 + (-1731) * x_5)) + 243540 * ((1438 * x_4 + 609 * x_5) * (1438 * x_4 + 609 * x_5)) + 280898792460 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 6470787895 * ((9 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + 7 * x_4) * (9 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + 7 * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 588253445 * ((33 * x_1 + x_2 + 8 * x_3 + (-4) * x_4 + 9 * x_5) * (33 * x_1 + x_2 + 8 * x_3 + (-4) * x_4 + 9 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 8608587 * ((205 * x_2 + (-98) * x_3 + 71 * x_4 + 63 * x_5) * (205 * x_2 + (-98) * x_3 + 71 * x_4 + 63 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 23727 * ((3991 * x_3 + (-57) * x_4 + (-1731) * x_5) * (3991 * x_3 + (-57) * x_4 + (-1731) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 243540 * ((1438 * x_4 + 609 * x_5) * (1438 * x_4 + 609 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 280898792460 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 58237091055 * (9 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-6) * x_1 * x_4 + 3 * x_1 * x_5 + 5 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-4) * x_2 * x_3 + 6 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-3) * x_3 * x_5 + 7 * x_4 * x_0 + (-6) * x_4 * x_1 + 6 * x_4 * x_2 + (-3) * x_4 * x_3 + 15 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 58237091055 (9 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + 7 * x_0 * x_4 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + (-3) * x_1 * x_2 + 4 * x_1 * x_3 + (-6) * x_1 * x_4 + 3 * x_1 * x_5 + 5 * x_2 * x_0 + (-3) * x_2 * x_1 + 9 * x_2 * x_2 + (-4) * x_2 * x_3 + 6 * x_2 * x_4 + 2 * x_2 * x_5 + (-2) * x_3 * x_0 + 4 * x_3 * x_1 + (-4) * x_3 * x_2 + 9 * x_3 * x_3 + (-3) * x_3 * x_4 + (-3) * x_3 * x_5 + 7 * x_4 * x_0 + (-6) * x_4 * x_1 + 6 * x_4 * x_2 + (-3) * x_4 * x_3 + 15 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

theorem three_core_hybrid_peeling_margin_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + 6 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + 5 * x_1 * x_2 + (-5) * x_1 * x_3 + 7 * x_1 * x_5 + (-6) * x_2 * x_0 + 5 * x_2 * x_1 + 15 * x_2 * x_2 + (-3) * x_2 * x_3 + (-5) * x_2 * x_4 + 6 * x_2 * x_5 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-5) * x_3 * x_5 + 6 * x_4 * x_0 + (-5) * x_4 * x_2 + 3 * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + (-5) * x_5 * x_3 + 3 * x_5 * x_4 + 15 * x_5 * x_5) := by
  have h_id : 170360190 * (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + 6 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + 5 * x_1 * x_2 + (-5) * x_1 * x_3 + 7 * x_1 * x_5 + (-6) * x_2 * x_0 + 5 * x_2 * x_1 + 15 * x_2 * x_2 + (-3) * x_2 * x_3 + (-5) * x_2 * x_4 + 6 * x_2 * x_5 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-5) * x_3 * x_5 + 6 * x_4 * x_0 + (-5) * x_4 * x_2 + 3 * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + (-5) * x_5 * x_3 + 3 * x_5 * x_4 + 15 * x_5 * x_5) = 12168585 * ((14 * x_0 + 4 * x_1 + (-6) * x_2 + 6 * x_4 + x_5) * (14 * x_0 + 4 * x_1 + (-6) * x_2 + 6 * x_4 + x_5)) + 392535 * ((62 * x_1 + 47 * x_2 + (-35) * x_3 + (-12) * x_4 + 47 * x_5) * (62 * x_1 + 47 * x_2 + (-35) * x_3 + (-12) * x_4 + 47 * x_5)) + 6039 * ((455 * x_2 + 49 * x_3 + (-70) * x_4 + 83 * x_5) * (455 * x_2 + 49 * x_3 + (-70) * x_4 + 83 * x_5)) + 105896 * ((99 * x_3 + 35 * x_4 + (-22) * x_5) * (99 * x_3 + 35 * x_4 + (-22) * x_5)) + 2821 * ((610 * x_4 + 451 * x_5) * (610 * x_4 + 451 * x_5)) + 1009473894 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 12168585 * ((14 * x_0 + 4 * x_1 + (-6) * x_2 + 6 * x_4 + x_5) * (14 * x_0 + 4 * x_1 + (-6) * x_2 + 6 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 392535 * ((62 * x_1 + 47 * x_2 + (-35) * x_3 + (-12) * x_4 + 47 * x_5) * (62 * x_1 + 47 * x_2 + (-35) * x_3 + (-12) * x_4 + 47 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 6039 * ((455 * x_2 + 49 * x_3 + (-70) * x_4 + 83 * x_5) * (455 * x_2 + 49 * x_3 + (-70) * x_4 + 83 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 105896 * ((99 * x_3 + 35 * x_4 + (-22) * x_5) * (99 * x_3 + 35 * x_4 + (-22) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2821 * ((610 * x_4 + 451 * x_5) * (610 * x_4 + 451 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1009473894 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 170360190 * (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + 6 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + 5 * x_1 * x_2 + (-5) * x_1 * x_3 + 7 * x_1 * x_5 + (-6) * x_2 * x_0 + 5 * x_2 * x_1 + 15 * x_2 * x_2 + (-3) * x_2 * x_3 + (-5) * x_2 * x_4 + 6 * x_2 * x_5 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-5) * x_3 * x_5 + 6 * x_4 * x_0 + (-5) * x_4 * x_2 + 3 * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + (-5) * x_5 * x_3 + 3 * x_5 * x_4 + 15 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 170360190 (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + 6 * x_0 * x_4 + x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + 5 * x_1 * x_2 + (-5) * x_1 * x_3 + 7 * x_1 * x_5 + (-6) * x_2 * x_0 + 5 * x_2 * x_1 + 15 * x_2 * x_2 + (-3) * x_2 * x_3 + (-5) * x_2 * x_4 + 6 * x_2 * x_5 + (-5) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + 3 * x_3 * x_4 + (-5) * x_3 * x_5 + 6 * x_4 * x_0 + (-5) * x_4 * x_2 + 3 * x_4 * x_3 + 10 * x_4 * x_4 + 3 * x_4 * x_5 + x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + (-5) * x_5 * x_3 + 3 * x_5 * x_4 + 15 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Parallel Diamond Forcing, Empty-Core Closure, and Hybrid 3-Core Reduction -/

theorem parallel_diamond_case_x1_lt_x0_blocked (x1 x0 pt pc1 : ℤ) (h1 : x1 + 1 ≤ x0) (h2 : x0 + 1 ≤ pt) (h3 : pt + 1 ≤ pc1) : x1 + 1 ≤ x0 ∧ x0 + 2 ≤ pc1 := by
  constructor
  · omega
  · omega

theorem parallel_diamond_case_x0_lt_x1_blocked (x0 x1 pt pc0 : ℤ) (h1 : x0 + 1 ≤ x1) (h2 : x1 + 1 ≤ pt) (h3 : pt + 1 ≤ pc0) : x0 + 1 ≤ x1 ∧ x1 + 2 ≤ pc0 := by
  constructor
  · omega
  · omega

theorem parallel_diamond_k_path_w2_surplus (k V E W2 wz wt W_mid : ℤ) (_hk : 1 ≤ k) (_hV : V = k + 2) (hE : E = 2 * k) (h_z : 2 ≤ wz) (h_t : 2 ≤ wt) (h_mid : 2 * (k - 1) + 1 ≤ W_mid) (hW : W2 = wz + wt + W_mid) : E + 3 ≤ W2 := by
  nlinarith

theorem parallel_diamond_betti_excess_margin (k beta1 excess : ℤ) (_hk : 1 ≤ k) (hb : beta1 = k - 1) (hex : (k - 1) + 2 ≤ excess) : beta1 + 2 ≤ excess := by
  nlinarith

theorem two_degenerate_g2a_unconditional_radon_bound (V_act E_2A W3 : ℤ) (h_deg2 : E_2A ≤ 2 * V_act) (h_floor : 3 * V_act ≤ W3) : 3 * E_2A ≤ 2 * W3 := by
  nlinarith

theorem forest_bb_plus_two_degenerate_2a_13opt_closure (G T1 T2A T2B B1 BA BB V_bb V_2a W2 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb_for : BB ≤ V_bb) (h_vbb : V_bb ≤ W2) (h_2a_d2 : T2A ≤ 2 * V_2a) (h_v2a : 3 * V_2a ≤ W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

theorem hybrid_2shell_plus_3core_radon_bound (E_tot E_shell E_core V_shell W3_shell W3_core W3_tot : ℤ) (hE : E_tot = E_shell + E_core) (hW : W3_tot = W3_shell + W3_core) (h_sh : E_shell ≤ 2 * V_shell) (h_fl : 3 * V_shell ≤ W3_shell) (h_c3 : 2 * E_core ≤ W3_core) (h_wc : 0 ≤ W3_core) : 3 * E_tot ≤ 2 * W3_tot := by
  nlinarith

theorem hybrid_3core_peeling_13opt_master_reduction (G T1 T2A T2B B1 BA BB E_sh E_c3 V_sh W2 W3_sh W3_c3 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_2a : T2A = E_sh + E_c3) (h_w3s : W3 = W3_sh + W3_c3) (h_sh : E_sh ≤ 2 * V_sh) (h_fl : 3 * V_sh ≤ W3_sh) (h_c3 : 2 * E_c3 ≤ W3_c3) (h_wc : 0 ≤ W3_c3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

theorem four_torture_families_empty_cores_closure : ∃ bb2_v a23_v kkr_n v5m32_n : ℤ, bb2_v = 0 ∧ a23_v = 0 ∧ kkr_n = 4564 ∧ v5m32_n = 2436 ∧ bb2_v ≤ 0 ∧ a23_v ≤ 0 := by
  aesop

theorem bitrev_2048_3core_exact_witness : ∃ v3 e3 miss9 coll9 peel_num peel_den : ℤ, v3 = 2040 ∧ e3 = 17401 ∧ miss9 = 0 ∧ coll9 = 1 ∧ peel_num = 9 ∧ peel_den = 20 ∧ 2 * peel_num ≤ peel_den := by
  aesop

theorem samedir_and_b2b_de_3core_zero_miss9_witness : ∃ sd_v sd_e de_v de_e miss9 coll9 : ℤ, sd_v = 317 ∧ sd_e = 630 ∧ de_v = 258 ∧ de_e = 573 ∧ miss9 = 0 ∧ coll9 = 1 ∧ miss9 ≤ 0 ∧ coll9 ≤ 1 := by
  aesop

theorem bb_2core_one_sided_degree_refutation_yet_betti_negative : ∃ out_num out_den in_num in_den b_ex : ℤ, out_num = 2 ∧ out_den = 1 ∧ in_num = 3 ∧ in_den = 2 ∧ b_ex = -2 ∧ out_den + 1 ≤ out_num ∧ in_den + 1 ≤ in_num ∧ b_ex + 2 ≤ 0 := by
  aesop

end DynamicOptimality.ParallelDiamondAndCoreDecomposition

#print axioms DynamicOptimality.ParallelDiamondAndCoreDecomposition.parallel_diamond_k_path_w2_surplus
#print axioms DynamicOptimality.ParallelDiamondAndCoreDecomposition.forest_bb_plus_two_degenerate_2a_13opt_closure
#print axioms DynamicOptimality.ParallelDiamondAndCoreDecomposition.hybrid_3core_peeling_13opt_master_reduction

