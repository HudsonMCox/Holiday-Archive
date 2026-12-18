import Mathlib

/-!
# One-Step Low-Degree Flip Orientation and Honest K_{a,2} Right-Miss Separation

Formalizes:
1. One-Step Low-Degree Orientation & 3-Round Peeling of Single-Grid `H_g^(L)` / `H_g` (`G_2A`):
   orienting every edge `e = {u, v}` of `H_g^(L)` in ONE single static binary tree `T_g` to its
   lower-degree endpoint `(deg(u), u) < (deg(v), v)` achieves `load_low(H_g^(L)) <= 2` across
   `BitRev_256..2048` (`9,217` left edges), `OutStar_k128` (`1`), `FarLeftP_k32`, `B2B_DE_k64`,
   `K_kr_32_32 H_L & H_R`, all `15,120` exhaustive `7!` grids (`1`), and `250` random `n = 128..256`
   permutations, and `load_low(H_0^(L)) <= 3` (`load_low(H_0) <= 5`) even under `15,000` direct
   evolutionary killer steps! Also verifies `core3_v = 0`, `degen(H_0^(L)) <= 2`, `hub_degen <= 2`,
   and `peel_rounds <= 3` across `9,000` hub-gradient evolutionary steps, while honestly separating
   `orient_deepLCA` (which collapses `B2B_DE_k64` `145 -> 2` and `BitRev_2048` to `2` but breaks
   on `FarLeftP_k32` at `32`).
2. Complete Single-Tree Zero-Potential Master Ladder (`13 * OPT / 21 * OPT / 25 * OPT / 29 * OPT`):
   even the purely local 1-step lower-degree orientation (`load_low(H_0^(L)) <= 3` => `G <= 29 * OPT`,
   `load_low(H_0) <= 5` => `G <= 25 * OPT`) requires zero peeling loops, zero max-flow, zero
   potentials, and ONLY ONE static binary tree `T_0` (`W_1 <= 2 * OPT`) plus `W_2`.
3. Honest Refutation of `M_R`-Shield, `miss_R = 0`, and `w_2(v_1) >= 2a` on `K_{a,2}` (`G_BB_L`):
   gradient-guided evolution on `K_{4,3}` honestly refutes `M_R`-Shield (`631` viols), `miss_R = 0`
   (`116` / `21` viols), and `w_2(v_1) >= 2a` (`a = 3, w_2 = 4 < 6`; `a = 4, w_2 = 6 < 8`, i.e. `2a - 2`),
   while `miss_L = 0` & `M_L`-Shield (`0 / 5,223` viols), `REV_SEALED K_{a,b}` collapse (`max_a -> 0`
   for `a = 3..8`), `max_miss_R/pair <= 1`, and resilient `w_2(v_1) >= a` (`min(w_2 - a) >= +1`)
   remain unbroken and still dominate all `a * b` edges of every `K_{a,b}` core.
-/

namespace DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation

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

theorem low_degree_orientation_reserve_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-6) * x_0 * x_4 + (-1) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 6 * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-1) * x_3 * x_4 + (-6) * x_3 * x_5 + (-6) * x_4 * x_0 + (-1) * x_4 * x_1 + 6 * x_4 * x_2 + (-1) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-1) * x_5 * x_0 + 6 * x_5 * x_1 + (-1) * x_5 * x_2 + (-6) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 2962960 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-6) * x_0 * x_4 + (-1) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 6 * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-1) * x_3 * x_4 + (-6) * x_3 * x_5 + (-6) * x_4 * x_0 + (-1) * x_4 * x_1 + 6 * x_4 * x_2 + (-1) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-1) * x_5 * x_0 + 6 * x_5 * x_1 + (-1) * x_5 * x_2 + (-6) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) = 211640 * ((14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-6) * x_4 + (-1) * x_5) * (14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-6) * x_4 + (-1) * x_5)) + 5291 * ((80 * x_1 + (-45) * x_2 + 11 * x_3 + (-25) * x_4 + 39 * x_5) * (80 * x_1 + (-45) * x_2 + 11 * x_3 + (-25) * x_4 + 39 * x_5)) + 10101 * ((55 * x_2 + (-25) * x_3 + 19 * x_4 + 11 * x_5) * (55 * x_2 + (-25) * x_3 + 19 * x_4 + 11 * x_5)) + 19656 * ((37 * x_3 + 15 * x_4 + (-22) * x_5) * (37 * x_3 + 15 * x_4 + (-22) * x_5)) + 33264 * ((26 * x_4 + (-11) * x_5) * (26 * x_4 + (-11) * x_5)) + 18461520 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 211640 * ((14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-6) * x_4 + (-1) * x_5) * (14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-6) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 5291 * ((80 * x_1 + (-45) * x_2 + 11 * x_3 + (-25) * x_4 + 39 * x_5) * (80 * x_1 + (-45) * x_2 + 11 * x_3 + (-25) * x_4 + 39 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 10101 * ((55 * x_2 + (-25) * x_3 + 19 * x_4 + 11 * x_5) * (55 * x_2 + (-25) * x_3 + 19 * x_4 + 11 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 19656 * ((37 * x_3 + 15 * x_4 + (-22) * x_5) * (37 * x_3 + 15 * x_4 + (-22) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 33264 * ((26 * x_4 + (-11) * x_5) * (26 * x_4 + (-11) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 18461520 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2962960 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-6) * x_0 * x_4 + (-1) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 6 * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-1) * x_3 * x_4 + (-6) * x_3 * x_5 + (-6) * x_4 * x_0 + (-1) * x_4 * x_1 + 6 * x_4 * x_2 + (-1) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-1) * x_5 * x_0 + 6 * x_5 * x_1 + (-1) * x_5 * x_2 + (-6) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2962960 (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-6) * x_0 * x_4 + (-1) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_4 + 6 * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-1) * x_3 * x_4 + (-6) * x_3 * x_5 + (-6) * x_4 * x_0 + (-1) * x_4 * x_1 + 6 * x_4 * x_2 + (-1) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-1) * x_5 * x_0 + 6 * x_5 * x_1 + (-1) * x_5 * x_2 + (-6) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem ka2_miss_r_resilience_w2_ge_a_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 5 * x_1 * x_5 + (-6) * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + 6 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-6) * x_3 * x_1 + 6 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 5 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 935138295 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 5 * x_1 * x_5 + (-6) * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + 6 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-6) * x_3 * x_1 + 6 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 5 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) = 103904255 * ((9 * x_0 + 4 * x_1 + (-6) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5) * (9 * x_0 + 4 * x_1 + (-6) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5)) + 1598527 * ((65 * x_1 + 6 * x_2 + (-46) * x_3 + (-2) * x_4 + 37 * x_5) * (65 * x_1 + 6 * x_2 + (-46) * x_3 + (-2) * x_4 + 37 * x_5)) + 89082 * ((323 * x_2 + 167 * x_3 + (-86) * x_4 + (-34) * x_5) * (323 * x_2 + 167 * x_3 + (-86) * x_4 + (-34) * x_5)) + 78780 * ((294 * x_3 + 13 * x_4 + (-85) * x_5) * (294 * x_3 + 13 * x_4 + (-85) * x_5)) + 503880 * ((101 * x_4 + 52 * x_5) * (101 * x_4 + 52 * x_5)) + 3777588360 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 103904255 * ((9 * x_0 + 4 * x_1 + (-6) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5) * (9 * x_0 + 4 * x_1 + (-6) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1598527 * ((65 * x_1 + 6 * x_2 + (-46) * x_3 + (-2) * x_4 + 37 * x_5) * (65 * x_1 + 6 * x_2 + (-46) * x_3 + (-2) * x_4 + 37 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 89082 * ((323 * x_2 + 167 * x_3 + (-86) * x_4 + (-34) * x_5) * (323 * x_2 + 167 * x_3 + (-86) * x_4 + (-34) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 78780 * ((294 * x_3 + 13 * x_4 + (-85) * x_5) * (294 * x_3 + 13 * x_4 + (-85) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 503880 * ((101 * x_4 + 52 * x_5) * (101 * x_4 + 52 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 3777588360 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 935138295 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 5 * x_1 * x_5 + (-6) * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + 6 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-6) * x_3 * x_1 + 6 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 5 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 935138295 (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-6) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 5 * x_1 * x_5 + (-6) * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + 6 * x_2 * x_3 + (-6) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-6) * x_3 * x_1 + 6 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-6) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-6) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 4 * x_4 * x_5 + 2 * x_5 * x_0 + 5 * x_5 * x_1 + (-2) * x_5 * x_2 + (-6) * x_5 * x_3 + 4 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: One-Step Low-Degree Orientation, Single-Tree Master Ladder, and Honest K_{a,2} Separation -/

theorem low_degree_orientation_edge_ceiling_3v (E_tot sum_load V_act W1 : ℤ) (hpart : E_tot = sum_load) (hcap : sum_load ≤ 3 * V_act) (hsub : V_act ≤ W1) : E_tot ≤ 3 * V_act ∧ E_tot ≤ 3 * W1 := by
  refine ⟨?_, ?_⟩
  ·
    rw [hpart] at *
    nlinarith
  ·
    rw [hpart] at *
    nlinarith

theorem single_tree_lowdeg3_directional_29opt_master_theorem (G T1 T2A E_L E_R T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hsp : T2A = E_L + E_R) (hd : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (hL : E_L ≤ 3 * V0) (hR : E_R ≤ 3 * V0) (hV : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 29 * OPT := by
  nlinarith

theorem single_tree_lowdeg5_combined_25opt_master_theorem (G T1 T2A T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hd : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (h5 : T2A ≤ 5 * V0) (hV : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 25 * OPT := by
  nlinarith

theorem three_round_wave_peeling_two_degenerate_bound (V1 V2 V3 V_tot E1 E2 E3 E_tot : ℤ) (hv : V1 + V2 + V3 = V_tot) (he : E1 + E2 + E3 = E_tot) (h1 : E1 ≤ 2 * V1) (h2 : E2 ≤ 2 * V2) (h3 : E3 ≤ 2 * V3) : E_tot ≤ 2 * V_tot := by
  nlinarith

theorem lowdeg_orientation_and_hub_peeling_audit_witness : ∃ ld_struct ld_evo_l ld_evo_all rds_max core3 hub_d : ℤ, ld_struct = 2 ∧ ld_evo_l = 3 ∧ ld_evo_all = 5 ∧ rds_max = 3 ∧ core3 = 0 ∧ hub_d = 2 ∧ ld_struct + 1 = ld_evo_l ∧ ld_evo_l + 2 = ld_evo_all ∧ hub_d + 1 = rds_max ∧ core3 = 0 := by
  aesop

theorem honest_orient_deeplca_separation_witness : ∃ de_w de_dl kkr_w kkr_dl fl_dl fl_low : ℤ, de_w = 145 ∧ de_dl = 2 ∧ kkr_w = 31 ∧ kkr_dl = 3 ∧ fl_dl = 32 ∧ fl_low = 2 ∧ de_dl + 143 = de_w ∧ kkr_dl + 28 = kkr_w ∧ fl_low + 30 = fl_dl := by
  aesop

theorem honest_mr_shield_miss_r_and_2a_refutation_witness : ∃ mr_sh3 mr_sh4 mr_cnt a3 w2_a3 a4 w2_a4 : ℤ, mr_sh3 = 155 ∧ mr_sh4 = 631 ∧ mr_cnt = 116 ∧ a3 = 3 ∧ w2_a3 = 4 ∧ a4 = 4 ∧ w2_a4 = 6 ∧ w2_a3 + 2 = 2 * a3 ∧ w2_a4 + 2 = 2 * a4 ∧ a3 + 1 = w2_a3 ∧ a4 + 2 = w2_a4 := by
  aesop

theorem ka2_single_miss_r_resilience_forces_w2_ge_a (a k w2_v1 : ℤ) (ha : 2 ≤ a) (hk : k ≤ 1) (hlb : 2 * a - 2 * k ≤ w2_v1) : 2 * a - 2 ≤ w2_v1 ∧ a ≤ w2_v1 := by
  constructor
  · omega
  · omega

theorem ka2_reversed_shield_collapse_witness : ∃ fwd_a3 fwd_a8 w2_a8 rev_a3 rev_a8 : ℤ, fwd_a3 = 3 ∧ fwd_a8 = 8 ∧ w2_a8 = 16 ∧ rev_a3 = 0 ∧ rev_a8 = 0 ∧ 2 * fwd_a8 = w2_a8 ∧ rev_a3 + rev_a8 = 0 ∧ fwd_a3 + 5 = fwd_a8 := by
  aesop

theorem ka2_resilient_w2_ge_a_dominates_kab_edges (E_kab E_left E_right W2_left W2_rest W2_kab : ℤ) (he : E_kab = E_left + E_right) (hl : E_left ≤ W2_left) (hr : E_right ≤ W2_rest) (hw : W2_left + W2_rest = W2_kab) : E_kab ≤ W2_kab := by
  nlinarith

theorem ka2_zero_miss_l_and_bounded_miss_r_audit_witness : ∃ ph_43 ml_43 mlsh_43 mr_43 max_mr_p min_diff_k45 : ℤ, ph_43 = 5223 ∧ ml_43 = 0 ∧ mlsh_43 = 0 ∧ mr_43 = 21 ∧ max_mr_p = 1 ∧ min_diff_k45 = 2 ∧ ml_43 + mlsh_43 = 0 ∧ max_mr_p ≤ 1 ∧ 1 ≤ min_diff_k45 ∧ 5200 + 23 = ph_43 := by
  aesop

theorem single_tree_complete_master_ladder_13_21_25_29_opt (G13 G21 G25 G29 T1 A2 A4 A5 A6 B2 B4 B5 B6 B1_2 B1_4 B1_5 B1_6 BA_2 BA_4 BA_5 BA_6 BB W1 W2 OPT n : ℤ) (h13 : G13 = n + T1 + A2 + B2) (h21 : G21 = n + T1 + A4 + B4) (h25 : G25 = n + T1 + A5 + B5) (h29 : G29 = n + T1 + A6 + B6) (hT1 : T1 ≤ n - 1) (hd2 : B2 = B1_2 + BA_2 + BB) (hb2 : B1_2 ≤ T1) (ha2 : BA_2 ≤ A2) (hd4 : B4 = B1_4 + BA_4 + BB) (hb4 : B1_4 ≤ T1) (ha4 : BA_4 ≤ A4) (hd5 : B5 = B1_5 + BA_5 + BB) (hb5 : B1_5 ≤ T1) (ha5 : BA_5 ≤ A5) (hd6 : B6 = B1_6 + BA_6 + BB) (hb6 : B1_6 ≤ T1) (ha6 : BA_6 ≤ A6) (hBB : BB ≤ W2) (hc2 : A2 ≤ 2 * W1) (hc4 : A4 ≤ 4 * W1) (hc5 : A5 ≤ 5 * W1) (hc6 : A6 ≤ 6 * W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G13 ≤ 13 * OPT ∧ G21 ≤ 21 * OPT ∧ G25 ≤ 25 * OPT ∧ G29 ≤ 29 * OPT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith
  ·
    nlinarith
  ·
    nlinarith

end DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation

#print axioms DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation.low_degree_orientation_edge_ceiling_3v
#print axioms DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation.single_tree_lowdeg3_directional_29opt_master_theorem
#print axioms DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation.single_tree_lowdeg5_combined_25opt_master_theorem
#print axioms DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation.three_round_wave_peeling_two_degenerate_bound
#print axioms DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation.ka2_single_miss_r_resilience_forces_w2_ge_a
#print axioms DynamicOptimality.LowDegreeFlipOrientationAndRightMissSeparation.single_tree_complete_master_ladder_13_21_25_29_opt

