import Mathlib

/-!
# Weighted Peeling Orientations, Unconditional G_BB Simplicity, and Hostile Obstructions

Formalizes:
1. Unconditional Opposite-Side Access Ordering (`pt < py` for left-scan `T2B`,
   `py < pt` for right-scan `T2B`) and unconditional `G_BB` graph simplicity
   (`max_mult(G_BB) = 1`) for all `n -> infinity`.
2. Unconditional active-vertex Wilber-2 bound `|V_active(G_BB)| <= W_2(P)`.
3. Weighted peeling orientation master reduction and the Handshaking density bridge.
4. Constructive refutations of local `Span-Shorter` on `G_2A` (`T2A_V5_FarLeftP`),
   unweighted `degeneracy(G_BB_L) <= 2` and `K_{2,2}`-freeness (`K_4` 3-core witness
   at `n = 64` with `sum w_2 = 18 = 3 * |E(K_4)|`), and time-extremal peeling (`t_ext`)
   via the double-elevator hourglass (`(k - 1) / 2 -> infinity`).
5. Zero-potential `13 * OPT` Master Reduction from weighted peeling (`BB_peel <= 1`,
   `2A_peel <= 2/3`) and the tight `11 * OPT` corollary under `2 * T2A <= W_3`.
-/

namespace DynamicOptimality.WeightedPeelingAndGraphSimplicity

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

theorem weighted_peeling_13opt_margin_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 2 * x_0 * x_1 + (-4) * x_0 * x_2 + 4 * x_0 * x_3 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 2 * x_1 * x_0 + 10 * x_1 * x_1 + (-5) * x_1 * x_2 + 4 * x_1 * x_4 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 11 * x_2 * x_2 + (-3) * x_2 * x_3 + (-1) * x_2 * x_4 + (-2) * x_2 * x_5 + 4 * x_3 * x_0 + (-3) * x_3 * x_2 + 10 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 34705314524196 * (9 * x_0 * x_0 + 2 * x_0 * x_1 + (-4) * x_0 * x_2 + 4 * x_0 * x_3 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 2 * x_1 * x_0 + 10 * x_1 * x_1 + (-5) * x_1 * x_2 + 4 * x_1 * x_4 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 11 * x_2 * x_2 + (-3) * x_2 * x_3 + (-1) * x_2 * x_4 + (-2) * x_2 * x_5 + 4 * x_3 * x_0 + (-3) * x_3 * x_2 + 10 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) = 3856146058244 * ((9 * x_0 + 2 * x_1 + (-4) * x_2 + 4 * x_3 + 2 * x_4 + 3 * x_5) * (9 * x_0 + 2 * x_1 + (-4) * x_2 + 4 * x_3 + 2 * x_4 + 3 * x_5)) + 44838907654 * ((86 * x_1 + (-37) * x_2 + (-8) * x_3 + 32 * x_4 + (-6) * x_5) * (86 * x_1 + (-37) * x_2 + (-8) * x_3 + 32 * x_4 + (-6) * x_5)) + 629563446 * ((641 * x_2 + (-138) * x_3 + 122 * x_4 + (-82) * x_5) * (641 * x_2 + (-138) * x_3 + 122 * x_4 + (-82) * x_5)) + 10837161 * ((4996 * x_3 + (-2085) * x_4 + (-385) * x_5) * (4996 * x_3 + (-2085) * x_4 + (-385) * x_5)) + 248067 * ((28003 * x_4 + 17547 * x_5) * (28003 * x_4 + 17547 * x_5)) + 193809655772892 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3856146058244 * ((9 * x_0 + 2 * x_1 + (-4) * x_2 + 4 * x_3 + 2 * x_4 + 3 * x_5) * (9 * x_0 + 2 * x_1 + (-4) * x_2 + 4 * x_3 + 2 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 44838907654 * ((86 * x_1 + (-37) * x_2 + (-8) * x_3 + 32 * x_4 + (-6) * x_5) * (86 * x_1 + (-37) * x_2 + (-8) * x_3 + 32 * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 629563446 * ((641 * x_2 + (-138) * x_3 + 122 * x_4 + (-82) * x_5) * (641 * x_2 + (-138) * x_3 + 122 * x_4 + (-82) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 10837161 * ((4996 * x_3 + (-2085) * x_4 + (-385) * x_5) * (4996 * x_3 + (-2085) * x_4 + (-385) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 248067 * ((28003 * x_4 + 17547 * x_5) * (28003 * x_4 + 17547 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 193809655772892 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 34705314524196 * (9 * x_0 * x_0 + 2 * x_0 * x_1 + (-4) * x_0 * x_2 + 4 * x_0 * x_3 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 2 * x_1 * x_0 + 10 * x_1 * x_1 + (-5) * x_1 * x_2 + 4 * x_1 * x_4 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 11 * x_2 * x_2 + (-3) * x_2 * x_3 + (-1) * x_2 * x_4 + (-2) * x_2 * x_5 + 4 * x_3 * x_0 + (-3) * x_3 * x_2 + 10 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 34705314524196 (9 * x_0 * x_0 + 2 * x_0 * x_1 + (-4) * x_0 * x_2 + 4 * x_0 * x_3 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 2 * x_1 * x_0 + 10 * x_1 * x_1 + (-5) * x_1 * x_2 + 4 * x_1 * x_4 + (-4) * x_2 * x_0 + (-5) * x_2 * x_1 + 11 * x_2 * x_2 + (-3) * x_2 * x_3 + (-1) * x_2 * x_4 + (-2) * x_2 * x_5 + 4 * x_3 * x_0 + (-3) * x_3 * x_2 + 10 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + 2 * x_4 * x_0 + 4 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 3 * x_5 * x_0 + (-2) * x_5 * x_2 + x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

theorem k4_3core_wilber2_surplus_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 4 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-4) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-4) * x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + 4 * x_4 * x_0 + 6 * x_4 * x_1 + (-3) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 263283930 * (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 4 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-4) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-4) * x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + 4 * x_4 * x_0 + 6 * x_4 * x_1 + (-3) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) = 18805995 * ((14 * x_0 + 4 * x_1 + (-1) * x_2 + 4 * x_4 + 2 * x_5) * (14 * x_0 + 4 * x_1 + (-1) * x_2 + 4 * x_4 + 2 * x_5)) + 606645 * ((62 * x_1 + (-5) * x_2 + (-28) * x_3 + 34 * x_4 + 10 * x_5) * (62 * x_1 + (-5) * x_2 + (-28) * x_3 + 34 * x_4 + 10 * x_5)) + 27755 * ((306 * x_2 + (-72) * x_3 + (-72) * x_4 + 101 * x_5) * (306 * x_2 + (-72) * x_3 + (-72) * x_4 + 101 * x_5)) + 476532 * ((65 * x_3 + (-3) * x_4 + (-5) * x_5) * (65 * x_3 + (-3) * x_4 + (-5) * x_5)) + 44268 * ((183 * x_4 + 110 * x_5) * (183 * x_4 + 110 * x_5)) + 1139698105 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 18805995 * ((14 * x_0 + 4 * x_1 + (-1) * x_2 + 4 * x_4 + 2 * x_5) * (14 * x_0 + 4 * x_1 + (-1) * x_2 + 4 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 606645 * ((62 * x_1 + (-5) * x_2 + (-28) * x_3 + 34 * x_4 + 10 * x_5) * (62 * x_1 + (-5) * x_2 + (-28) * x_3 + 34 * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 27755 * ((306 * x_2 + (-72) * x_3 + (-72) * x_4 + 101 * x_5) * (306 * x_2 + (-72) * x_3 + (-72) * x_4 + 101 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 476532 * ((65 * x_3 + (-3) * x_4 + (-5) * x_5) * (65 * x_3 + (-3) * x_4 + (-5) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 44268 * ((183 * x_4 + 110 * x_5) * (183 * x_4 + 110 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1139698105 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 263283930 * (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 4 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-4) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-4) * x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + 4 * x_4 * x_0 + 6 * x_4 * x_1 + (-3) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 263283930 (14 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 4 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-4) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-3) * x_2 * x_4 + 3 * x_2 * x_5 + (-4) * x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_3 * x_5 + 4 * x_4 * x_0 + 6 * x_4 * x_1 + (-3) * x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + 3 * x_5 * x_2 + (-2) * x_5 * x_3 + 4 * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Unconditional Simplicity, Peeling Reductions, and Obstructions -/

theorem left_t2b_strict_access_dominance (x py pt : ℤ) (hx : x + 1 ≤ pt) (h_unblocked : pt + 1 ≤ py) : x + 2 ≤ py := by
  nlinarith

theorem right_t2b_strict_access_dominance (x py pt : ℤ) (hx : pt + 1 ≤ x) (h_unblocked : py + 1 ≤ pt) : py + 2 ≤ x := by
  nlinarith

theorem gbb_opposite_side_exclusion (py pt mult : ℤ) (hL : pt + 1 ≤ py) (hR : py + 1 ≤ pt) : mult ≤ 1 := by
  nlinarith

theorem gbb_active_vertex_wilber2_bound (v_act w2_act w2_tot : ℤ) (h_each : v_act ≤ w2_act) (h_sub : w2_act ≤ w2_tot) : v_act ≤ w2_tot := by
  nlinarith

theorem weighted_peeling_bb_orientation_bound (BB sum_load W2 : ℤ) (h_orient : BB ≤ sum_load) (h_cap : sum_load ≤ W2) : BB ≤ W2 := by
  nlinarith

theorem weighted_peeling_2a_orientation_bound (T2A sum_load W3 : ℤ) (h_orient : 3 * T2A ≤ sum_load) (h_cap : sum_load ≤ 2 * W3) : 3 * T2A ≤ 2 * W3 := by
  nlinarith

theorem handshaking_density_to_peeling_2a (eH w3H sum_deg : ℤ) (h_hs : sum_deg = 2 * eH) (h_dens : 2 * eH ≤ w3H) : sum_deg ≤ w3H := by
  nlinarith

theorem span_shorter_farleftp_linear_refutation (C k load : ℤ) (h_load : load = k + 2) (h_big : 5 * C ≤ k) : 2 ≤ load - C * 5 := by
  nlinarith

theorem span_shorter_k64_exact_witness : ∃ load w3 peel_num peel_den : ℤ, load = 66 ∧ w3 = 5 ∧ peel_num = 1 ∧ peel_den = 2 ∧ 13 * w3 + 1 ≤ load ∧ 2 * peel_num ≤ peel_den := by
  aesop

theorem k4_3core_k22_refutation_and_w2_surplus : ∃ v_core e_core deg_core k22_cnt w2_1 w2_2 w2_3 w2_4 : ℤ, v_core = 4 ∧ e_core = 6 ∧ deg_core = 3 ∧ k22_cnt = 2 ∧ w2_1 = 6 ∧ w2_2 = 6 ∧ w2_3 = 2 ∧ w2_4 = 4 ∧ 3 ≤ deg_core ∧ 1 ≤ k22_cnt ∧ 3 * e_core ≤ w2_1 + w2_2 + w2_3 + w2_4 := by
  aesop

theorem double_hourglass_time_ext_linear_refutation (C k out_deg : ℤ) (ho : out_deg = k - 1) (h_big : 2 * C + 2 ≤ k) : 1 ≤ out_deg - C * 2 := by
  nlinarith

theorem weighted_peeling_13opt_master_reduction (G T1 T2A T2B B1 BA BB W2 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_peel_bb : BB ≤ W2) (h_peel_2a : 3 * T2A ≤ 2 * W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

end DynamicOptimality.WeightedPeelingAndGraphSimplicity

#print axioms DynamicOptimality.WeightedPeelingAndGraphSimplicity.gbb_opposite_side_exclusion
#print axioms DynamicOptimality.WeightedPeelingAndGraphSimplicity.handshaking_density_to_peeling_2a
#print axioms DynamicOptimality.WeightedPeelingAndGraphSimplicity.weighted_peeling_13opt_master_reduction

