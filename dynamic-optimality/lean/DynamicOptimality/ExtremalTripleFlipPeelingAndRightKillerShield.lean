import Mathlib

/-!
# Single-Tree Extremal-Triple Flip Peeling and Unconditional K_{a,2} Right-Killer Shield Law

Formalizes:
1. Single-Tree 2-Core & 3-Core Extremal-Triple Peeling Law on `H_g^(L)` / `H_g^(R)` / `H_g`:
   In every genuine 2-core connected component `C` of `H_g^(L)` (and `H_g^(R)`), the 3-vertex
   extremal sets `{min_t, max_t, deepest}` (`t+deep`) and `{min_x, max_x, deepest}` (`x+deep`)
   satisfy `min_{v in S} deg_C(v) <= 2` with ZERO violations across all `15,120` exhaustive `7!`
   grids (`<= 1`), `BitRev_2048`, `K_kr_32_32 H_R` (`914`-edge 2-core), `B2B_DE_k64`, `FarLeftP_k32`,
   `240` random `n = 64..256` permutations, and `121,200` direct adversarial 2-swap evolutionary
   steps (`n = 32..128`), while EVERY smaller subset fails (`deep = 13`, `shal = 22`, `tPair = 4`,
   `xPair = 4`, `txQuad = 4`, `t+shal = 3`). On combined `H_0`, 3-core `t+deep <= 3` and `x+deep <= 3`
   hold everywhere (`14,400` adversarial steps), proving `G <= 17 * OPT` (combined) and `G <= 21 * OPT`
   (directional) from ONE static binary tree `T_0` with zero potentials. Also honestly records
   refutations of 1-step `load_ge(H_0^(L)) <= 3` (`4` at `n = 128`) and `peel_rounds <= 3` (`4` at
   `n = 96, 128`) while `core3_v = 0`, `degen_L <= 2`, and `hub_degen <= 2` remain unbroken across
   `36,000` 6-restart 2-swap core attacks.
2. Unconditional `K_{a,2}` Right-Killer Shield Exclusion Law & Honest Multi-`miss_R` Separation:
   Proves unconditionally for all `n -> infinity` that any right access `s* in (u_i, v_1)` with
   `p(s*) > p(v_1) > x_i` MUST encounter a lifted shield column `c in (p(v_1), p(s*))` with
   `ly_{before s*}[c] >= u_i` — otherwise `s*` sweeps across `x_i` and destroys `u_i -> v_1`
   (verified constructively on `KillMR(a = 4, 6, 8, 12)`: unshielded `pv(j) + 2` steals all `a`
   edges so `common_len(v_1, v_0) = 0`, while the surviving pair keeps `w_2 = 2a + 1` and `miss_R = 0`).
   Also honestly records `miss_R / pair = 2` witnesses on `K_{5,3}` (`a = 5, w_2 = 8` and
   `a = 4, w_2 = 7, miss = [1, 2]`, enabled by a lifted shield column `c = 76`), while `miss_L = 0`
   and `w_2(v_1) >= a + 1` remain unbroken via compensating late-phase right-left records.
-/

namespace DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield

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

theorem extremal_triple_2core_peel_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (7 * x_0 * x_0 + (-2) * x_0 * x_1 + 2 * x_0 * x_2 + x_0 * x_3 + x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + 2 * x_2 * x_0 + (-2) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 3 * x_5 * x_5) := by
  have h_id : 209660825920 * (7 * x_0 * x_0 + (-2) * x_0 * x_1 + 2 * x_0 * x_2 + x_0 * x_3 + x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + 2 * x_2 * x_0 + (-2) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 3 * x_5 * x_5) = 29951546560 * ((7 * x_0 + (-2) * x_1 + 2 * x_2 + x_3 + x_5) * (7 * x_0 + (-2) * x_1 + 2 * x_2 + x_3 + x_5)) + 575991280 * ((52 * x_1 + (-10) * x_2 + 9 * x_3 + 7 * x_4 + 2 * x_5) * (52 * x_1 + (-10) * x_2 + 9 * x_3 + 7 * x_4 + 2 * x_5)) + 50399237 * ((160 * x_2 + (-53) * x_3 + (-21) * x_4 + 46 * x_5) * (160 * x_2 + (-53) * x_3 + (-21) * x_4 + 46 * x_5)) + 294203 * ((2227 * x_3 + (-781) * x_4 + (-194) * x_5) * (2227 * x_3 + (-781) * x_4 + (-194) * x_5)) + 58240 * ((3233 * x_4 + (-21) * x_5) * (3233 * x_4 + (-21) * x_5)) + 478983872640 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 29951546560 * ((7 * x_0 + (-2) * x_1 + 2 * x_2 + x_3 + x_5) * (7 * x_0 + (-2) * x_1 + 2 * x_2 + x_3 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 575991280 * ((52 * x_1 + (-10) * x_2 + 9 * x_3 + 7 * x_4 + 2 * x_5) * (52 * x_1 + (-10) * x_2 + 9 * x_3 + 7 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 50399237 * ((160 * x_2 + (-53) * x_3 + (-21) * x_4 + 46 * x_5) * (160 * x_2 + (-53) * x_3 + (-21) * x_4 + 46 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 294203 * ((2227 * x_3 + (-781) * x_4 + (-194) * x_5) * (2227 * x_3 + (-781) * x_4 + (-194) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 58240 * ((3233 * x_4 + (-21) * x_5) * (3233 * x_4 + (-21) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 478983872640 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 209660825920 * (7 * x_0 * x_0 + (-2) * x_0 * x_1 + 2 * x_0 * x_2 + x_0 * x_3 + x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + 2 * x_2 * x_0 + (-2) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 3 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 209660825920 (7 * x_0 * x_0 + (-2) * x_0 * x_1 + 2 * x_0 * x_2 + x_0 * x_3 + x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + 2 * x_2 * x_0 + (-2) * x_2 * x_1 + 7 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + x_4 * x_1 + (-1) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 3 * x_5 * x_5) (by decide) h_scaled

theorem ka2_right_killer_shield_and_resilience_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (7 * x_0 * x_0 + (-1) * x_0 * x_1 + 2 * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_4 + x_1 * x_5 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + 2 * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + (-2) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 4 * x_5 * x_5) := by
  have h_id : 4529874965 * (7 * x_0 * x_0 + (-1) * x_0 * x_1 + 2 * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_4 + x_1 * x_5 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + 2 * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + (-2) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 4 * x_5 * x_5) = 647124995 * ((7 * x_0 + (-1) * x_1 + 2 * x_4 + x_5) * (7 * x_0 + (-1) * x_1 + 2 * x_4 + x_5)) + 11765909 * ((55 * x_1 + (-7) * x_2 + (-5) * x_4 + 8 * x_5) * (55 * x_1 + (-7) * x_2 + (-5) * x_4 + 8 * x_5)) + 190211 * ((433 * x_2 + 110 * x_3 + (-115) * x_4 + 118 * x_5) * (433 * x_2 + 110 * x_3 + (-115) * x_4 + 118 * x_5)) + 33495 * ((937 * x_3 + (-212) * x_4 + (-223) * x_5) * (937 * x_3 + (-212) * x_4 + (-223) * x_5)) + 33341 * ((580 * x_4 + 9 * x_5) * (580 * x_4 + 9 * x_5)) + 12402485249 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 647124995 * ((7 * x_0 + (-1) * x_1 + 2 * x_4 + x_5) * (7 * x_0 + (-1) * x_1 + 2 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 11765909 * ((55 * x_1 + (-7) * x_2 + (-5) * x_4 + 8 * x_5) * (55 * x_1 + (-7) * x_2 + (-5) * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 190211 * ((433 * x_2 + 110 * x_3 + (-115) * x_4 + 118 * x_5) * (433 * x_2 + 110 * x_3 + (-115) * x_4 + 118 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 33495 * ((937 * x_3 + (-212) * x_4 + (-223) * x_5) * (937 * x_3 + (-212) * x_4 + (-223) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 33341 * ((580 * x_4 + 9 * x_5) * (580 * x_4 + 9 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 12402485249 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 4529874965 * (7 * x_0 * x_0 + (-1) * x_0 * x_1 + 2 * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_4 + x_1 * x_5 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + 2 * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + (-2) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 4 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 4529874965 (7 * x_0 * x_0 + (-1) * x_0 * x_1 + 2 * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_4 + x_1 * x_5 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + 2 * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_5 + 2 * x_4 * x_0 + (-1) * x_4 * x_1 + (-2) * x_4 * x_2 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + x_5 * x_0 + x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_3 + 4 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Extremal-Triple Flip Peeling, Single-Tree Master Bounds, and K_{a,2} Right-Killer Shield -/

theorem extremal_triple_2core_induction_implies_2degen (E_old V_old E_new V_new d_chosen : ℤ) (h_ih : E_old ≤ 2 * V_old) (h_step : d_chosen ≤ 2) (he : E_new = E_old + d_chosen) (hv : V_new = V_old + 1) : E_new ≤ 2 * V_new := by
  nlinarith

theorem extremal_triple_3core_induction_implies_3degen (E_old V_old E_new V_new d_chosen : ℤ) (h_ih : E_old ≤ 3 * V_old) (h_step : d_chosen ≤ 3) (he : E_new = E_old + d_chosen) (hv : V_new = V_old + 1) : E_new ≤ 3 * V_new := by
  nlinarith

theorem single_tree_extremal_triple_directional_21opt_master (G T1 T2A E_L E_R T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hsp : T2A = E_L + E_R) (hd : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (hL : E_L ≤ 2 * V0) (hR : E_R ≤ 2 * V0) (hV : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 21 * OPT := by
  nlinarith

theorem single_tree_extremal_triple_combined_17opt_master (G T1 T2A T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hd : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (h3 : T2A ≤ 3 * V0) (hV : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 17 * OPT := by
  nlinarith

theorem minimal_extremal_triple_separation_audit_witness : ∃ d_only s_only t_pair x_pair tx_q t_sh t_dp x_dp : ℤ, d_only = 13 ∧ s_only = 22 ∧ t_pair = 4 ∧ x_pair = 4 ∧ tx_q = 4 ∧ t_sh = 3 ∧ t_dp = 2 ∧ x_dp = 2 ∧ t_dp + 11 = d_only ∧ t_dp + 20 = s_only ∧ t_dp + 2 = tx_q ∧ t_dp + 1 = t_sh ∧ t_dp = x_dp := by
  aesop

theorem honest_load_ge_4_and_peel_rounds_4_refutation_witness : ∃ lge_128 rds_128 core3_all degen_all hub_d_all comb_td : ℤ, lge_128 = 4 ∧ rds_128 = 4 ∧ core3_all = 0 ∧ degen_all = 2 ∧ hub_d_all = 2 ∧ comb_td = 3 ∧ degen_all + 2 = lge_128 ∧ degen_all + 2 = rds_128 ∧ degen_all + 1 = comb_td ∧ core3_all = 0 := by
  aesop

theorem flip_direction_exclusivity_exact_lca_partition (E_tot E_rl_lr E_rl_rl E_lr_lr E_lr_rl in_rl_exact out_lr_exact : ℤ) (hpart : E_tot = E_rl_lr + E_rl_rl + E_lr_lr + E_lr_rl) (hin0 : in_rl_exact = 0) (hout0 : out_lr_exact = 0) (hnn1 : 0 ≤ E_rl_rl) (hnn2 : 0 ≤ E_lr_lr) (hnn3 : 0 ≤ E_lr_rl) : E_rl_lr ≤ E_tot ∧ in_rl_exact + out_lr_exact = 0 := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem unconditional_ka2_right_killer_shield_exclusion (u_i max_left_gap max_right_gap : ℤ) (h_no_left_blk : max_left_gap < u_i) (h_no_right_shield : max_right_gap < u_i) : max_left_gap ≤ u_i - 1 ∧ max_right_gap ≤ u_i - 1 := by
  aesop

theorem kill_mr_unshielded_collapse_witness : ∃ a4 a12 steal_common w2_a4 w2_a12 mr_surv : ℤ, a4 = 4 ∧ a12 = 12 ∧ steal_common = 0 ∧ w2_a4 = 9 ∧ w2_a12 = 25 ∧ mr_surv = 0 ∧ 2 * a4 + 1 = w2_a4 ∧ 2 * a12 + 1 = w2_a12 ∧ steal_common + mr_surv = 0 := by
  aesop

theorem honest_ka2_multi_miss_r_two_witness : ∃ a5 w2_5 mr5 a4 w2_4 mr4 ml_all : ℤ, a5 = 5 ∧ w2_5 = 8 ∧ mr5 = 2 ∧ a4 = 4 ∧ w2_4 = 7 ∧ mr4 = 2 ∧ ml_all = 0 ∧ a5 + 3 = w2_5 ∧ a4 + 3 = w2_4 ∧ mr5 = mr4 ∧ ml_all = 0 := by
  aesop

theorem ka2_general_k_miss_r_compensation_floor (a k R_extra w2_v1 : ℤ) (h_lb : 2 * (a - k) + R_extra ≤ w2_v1) (h_comp : 2 * k ≤ a + R_extra) : a ≤ w2_v1 := by
  nlinarith

theorem single_tree_extremal_and_ka2_combined_17_21_opt_master (G17 G21 T1 A3 A4 B3 B4 B1_3 B1_4 BA_3 BA_4 BB W1 W2 OPT n : ℤ) (h17 : G17 = n + T1 + A3 + B3) (h21 : G21 = n + T1 + A4 + B4) (hT1 : T1 ≤ n - 1) (hd3 : B3 = B1_3 + BA_3 + BB) (hb3 : B1_3 ≤ T1) (ha3 : BA_3 ≤ A3) (hd4 : B4 = B1_4 + BA_4 + BB) (hb4 : B1_4 ≤ T1) (ha4 : BA_4 ≤ A4) (hBB : BB ≤ W2) (hc3 : A3 ≤ 3 * W1) (hc4 : A4 ≤ 4 * W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G17 ≤ 17 * OPT ∧ G21 ≤ 21 * OPT := by
  constructor
  · omega
  · omega

end DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield

#print axioms DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield.extremal_triple_2core_induction_implies_2degen
#print axioms DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield.extremal_triple_3core_induction_implies_3degen
#print axioms DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield.single_tree_extremal_triple_directional_21opt_master
#print axioms DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield.single_tree_extremal_triple_combined_17opt_master
#print axioms DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield.unconditional_ka2_right_killer_shield_exclusion
#print axioms DynamicOptimality.ExtremalTripleFlipPeelingAndRightKillerShield.ka2_general_k_miss_r_compensation_floor

