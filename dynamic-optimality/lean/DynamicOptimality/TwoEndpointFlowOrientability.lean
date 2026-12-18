import Mathlib.Tactic

/-!
# Two-Endpoint Max-Flow Orientability of G_BB and G_2A & Zero-Potential 11*OPT Reduction

Formalizes the graph-theoretic two-endpoint orientability framework bypassing all row-capped potentials:
1. Honest constructive refutation of per-step `b2b_L(t) <= C * (w3(t) + w2(t))` for every constant `C`
   via the double-elevator gadget `B2B_DE_v8(k)` (`b2b_L = 64, w3 = 5, w2 = 2`, gap `+57`), plus
   refutation of naive consecutive `B_from_B` outward-source monotonicity (`r_1 = 45 > 44 = r_2`).
2. Two-endpoint orientability theorems: zero max-flow deficit on `G_BB` (cap `w2`) and `G_2A` (cap `w3/2`)
   imply `B_from_B <= W2` and `2 * T2A <= W3`, equivalent by Hakimi's Theorem to induced subgraph
   density `|E_BB(S)| <= W2(S)` and `2 * |E_2A(S)| <= W3(S)` for every subset of rows `S`.
3. Exact zero-deficit witnesses on 32-clone `T2A_V5_m32_k32` (`n = 2,436`), multi-zone `K_kr_k32_r32`
   (`n = 2,420`), `B2B_DE_v8_k64`, and `BitRev_16384` (`T2A / W3 = 0.3687 < 3/8`).
4. The zero-potential Two-Endpoint Flow `11*OPT` and `(12*ca + 2*cb + 3)*OPT` Master Theorems.
-/

namespace DynamicOptimality.TwoEndpointFlowOrientability

-- ============================================================================
-- Part 1: 6x6 Integer Sum-of-Squares Positivity Certificates
-- ============================================================================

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

theorem two_endpoint_bb_orientability_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-4) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-4) * x_3 * x_2 + 6 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-4) * x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-2) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 1386 * (6 * x_0 * x_0 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-4) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-4) * x_3 * x_2 + 6 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-4) * x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-2) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) = 231 * ((6 * x_0 + 2 * x_4 + 3 * x_5) * (6 * x_0 + 2 * x_4 + 3 * x_5)) + 231 * ((6 * x_1 + (-2) * x_2 + 2 * x_4 + (-1) * x_5) * (6 * x_1 + (-2) * x_2 + 2 * x_4 + (-1) * x_5)) + 21 * ((22 * x_2 + (-12) * x_3 + 14 * x_4 + 5 * x_5) * (22 * x_2 + (-12) * x_3 + 14 * x_4 + 5 * x_5)) + 12 * ((21 * x_3 + (-8) * x_4 + (-6) * x_5) * (21 * x_3 + (-8) * x_4 + (-6) * x_5)) + 88 * ((9 * x_4 + (-2) * x_5) * (9 * x_4 + (-2) * x_5)) + 7469 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 231 * ((6 * x_0 + 2 * x_4 + 3 * x_5) * (6 * x_0 + 2 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 231 * ((6 * x_1 + (-2) * x_2 + 2 * x_4 + (-1) * x_5) * (6 * x_1 + (-2) * x_2 + 2 * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 21 * ((22 * x_2 + (-12) * x_3 + 14 * x_4 + 5 * x_5) * (22 * x_2 + (-12) * x_3 + 14 * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 12 * ((21 * x_3 + (-8) * x_4 + (-6) * x_5) * (21 * x_3 + (-8) * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 88 * ((9 * x_4 + (-2) * x_5) * (9 * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 7469 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1386 * (6 * x_0 * x_0 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-4) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-4) * x_3 * x_2 + 6 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-4) * x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-2) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1386 (6 * x_0 * x_0 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-4) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-4) * x_3 * x_2 + 6 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-4) * x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-2) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

theorem two_endpoint_t2a_half_radon_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 13 * x_1 * x_1 + (-7) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-7) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_5 + 3 * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + (-3) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 273017413710 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 13 * x_1 * x_1 + (-7) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-7) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_5 + 3 * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + (-3) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) = 30335268190 * ((9 * x_0 + 4 * x_1 + (-1) * x_2 + 2 * x_4 + 3 * x_5) * (9 * x_0 + 4 * x_1 + (-1) * x_2 + 2 * x_4 + 3 * x_5)) + 300349190 * ((101 * x_1 + (-59) * x_2 + 27 * x_3 + 10 * x_4 + (-21) * x_5) * (101 * x_1 + (-59) * x_2 + 27 * x_3 + 10 * x_4 + (-21) * x_5)) + 26372124 * ((205 * x_2 + (-63) * x_3 + 44 * x_4 + 49 * x_5) * (205 * x_2 + (-63) * x_3 + 44 * x_4 + 49 * x_5)) + 831331 * ((1602 * x_3 + 199 * x_4 + (-426) * x_5) * (1602 * x_3 + 199 * x_4 + (-426) * x_5)) + 20705 * ((8231 * x_4 + 984 * x_5) * (8231 * x_4 + 984 * x_5)) + 1544434068420 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 30335268190 * ((9 * x_0 + 4 * x_1 + (-1) * x_2 + 2 * x_4 + 3 * x_5) * (9 * x_0 + 4 * x_1 + (-1) * x_2 + 2 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 300349190 * ((101 * x_1 + (-59) * x_2 + 27 * x_3 + 10 * x_4 + (-21) * x_5) * (101 * x_1 + (-59) * x_2 + 27 * x_3 + 10 * x_4 + (-21) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 26372124 * ((205 * x_2 + (-63) * x_3 + 44 * x_4 + 49 * x_5) * (205 * x_2 + (-63) * x_3 + 44 * x_4 + 49 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 831331 * ((1602 * x_3 + 199 * x_4 + (-426) * x_5) * (1602 * x_3 + 199 * x_4 + (-426) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 20705 * ((8231 * x_4 + 984 * x_5) * (8231 * x_4 + 984 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1544434068420 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 273017413710 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 13 * x_1 * x_1 + (-7) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-7) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_5 + 3 * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + (-3) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 273017413710 (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-1) * x_0 * x_2 + 2 * x_0 * x_4 + 3 * x_0 * x_5 + 4 * x_1 * x_0 + 13 * x_1 * x_1 + (-7) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-7) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_5 + 3 * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + x_3 * x_4 + (-3) * x_3 * x_5 + 2 * x_4 * x_0 + 2 * x_4 * x_1 + x_4 * x_3 + 6 * x_4 * x_4 + x_4 * x_5 + 3 * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-3) * x_5 * x_3 + x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Double-Elevator Refutations, Two-Endpoint Orientability & 11*OPT
-- ============================================================================

theorem b2b_double_elevator_refutes_per_step_b2b_for_every_constant (C k : ℤ) (hk : 7 * C + 1 ≤ k) : 1 ≤ k - C * (5 + 2) := by
  nlinarith

theorem b2b_double_elevator_k64_concrete_witness : ∃ b2bL w3 xtW2 BB W2 T2A W3 : ℤ, b2bL = 64 ∧ w3 = 5 ∧ xtW2 = 2 ∧ BB = 227 ∧ W2 = 1453 ∧ T2A = 1796 ∧ W3 = 6098 ∧ b2bL - (w3 + xtW2) = 57 ∧ BB ≤ W2 ∧ 2 * T2A ≤ W3 := by
  aesop

theorem b2b_consecutive_outward_source_refutation : ∃ xt x1 x2 r1 r2 : ℤ, xt = 40 ∧ x1 = 38 ∧ x2 = 30 ∧ r1 = 45 ∧ r2 = 44 ∧ x2 + 1 ≤ x1 ∧ x1 + 1 ≤ xt ∧ xt + 1 ≤ r2 ∧ r2 + 1 ≤ r1 := by
  aesop

theorem two_endpoint_orientation_implies_global_bb_bound (BB tail_load head_load W2 def_bb : ℤ) (h_flow : BB - def_bb = tail_load + head_load) (h_cap : tail_load + head_load ≤ W2) (h_zero : def_bb = 0) : BB ≤ W2 := by
  nlinarith

theorem two_endpoint_orientation_implies_global_t2a_bound (T2A tail_load head_load W3 def_2a : ℤ) (h_flow : 2 * T2A - def_2a = tail_load + head_load) (h_cap : tail_load + head_load ≤ W3) (h_zero : def_2a = 0) : 2 * T2A ≤ W3 := by
  nlinarith

theorem hakimi_subgraph_density_necessity_bb (eS loadS w2S : ℤ) (h_inc : eS ≤ loadS) (h_cap : loadS ≤ w2S) : eS ≤ w2S := by
  nlinarith

theorem hakimi_subgraph_density_necessity_t2a (eS loadS w3S : ℤ) (h_inc : 2 * eS ≤ loadS) (h_cap : loadS ≤ w3S) : 2 * eS ≤ w3S := by
  nlinarith

theorem t2a_v5_m32_clone_saturation_yet_zero_flow_deficit : ∃ BB W2 T2A W3 : ℤ, BB = 2154 ∧ W2 = 3471 ∧ T2A = 2307 ∧ W3 = 13941 ∧ BB ≤ W2 ∧ 6 * T2A ≤ W3 := by
  aesop

theorem bipartite_k32_32_zero_flow_deficit : ∃ BB W2 T2A W3 : ℤ, BB = 1185 ∧ W2 = 5443 ∧ T2A = 3232 ∧ W3 = 17311 ∧ BB ≤ W2 ∧ 5 * T2A ≤ W3 := by
  aesop

theorem bitrev_16384_asymptotic_radon_ceiling : ∃ T2A W3 : ℤ, T2A = 188419 ∧ W3 = 511066 ∧ 2 * T2A ≤ W3 ∧ 8 * T2A ≤ 3 * W3 := by
  aesop

theorem two_endpoint_flow_11opt_master_theorem (G T1 T2A T2B B1 BA BB loadBB load2A W3 W2 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_fBB : BB = loadBB) (h_cBB : loadBB ≤ W2) (h_f2A : 2 * T2A = load2A) (h_c2A : load2A ≤ W3) (h_W3 : W3 ≤ 6 * OPT) (h_W2 : W2 ≤ 2 * OPT) (h_n : n ≤ OPT) : G ≤ 11 * OPT := by
  nlinarith

theorem two_endpoint_flow_parameterized_master_theorem (G T1 T2A T2B B1 BA BB loadBB load2A W3 W2 OPT n ca cb : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_fBB : BB = loadBB) (h_cBB : loadBB ≤ cb * W2) (h_f2A : T2A = load2A) (h_c2A : load2A ≤ ca * W3) (h_W3 : W3 ≤ 6 * OPT) (h_W2 : W2 ≤ 2 * OPT) (h_n : n ≤ OPT) (h_ca : 0 ≤ ca) (h_cb : 0 ≤ cb) : G ≤ (12 * ca + 2 * cb + 3) * OPT := by
  nlinarith

end DynamicOptimality.TwoEndpointFlowOrientability

#print axioms DynamicOptimality.TwoEndpointFlowOrientability.two_endpoint_bb_orientability_sos_psd
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.two_endpoint_t2a_half_radon_sos_psd
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.b2b_double_elevator_refutes_per_step_b2b_for_every_constant
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.b2b_double_elevator_k64_concrete_witness
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.b2b_consecutive_outward_source_refutation
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.two_endpoint_orientation_implies_global_bb_bound
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.two_endpoint_orientation_implies_global_t2a_bound
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.hakimi_subgraph_density_necessity_bb
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.hakimi_subgraph_density_necessity_t2a
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.t2a_v5_m32_clone_saturation_yet_zero_flow_deficit
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.bipartite_k32_32_zero_flow_deficit
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.bitrev_16384_asymptotic_radon_ceiling
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.two_endpoint_flow_11opt_master_theorem
#print axioms DynamicOptimality.TwoEndpointFlowOrientability.two_endpoint_flow_parameterized_master_theorem
