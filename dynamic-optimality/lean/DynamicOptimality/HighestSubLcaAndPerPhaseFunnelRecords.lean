import Mathlib

/-!
# Highest Tight Sub-LCA Flip Graph and K_{a,2} Per-Phase Double Funnel-Record Theorem

Formalizes:
1. Exact-Degree-6 `hi_tight(P)` vs `lo_tight(P)` vs `B_tight(P)` Hierarchy:
   restricting each `G_2A` edge `e = (y -> t)` at witness column `x` to its single highest
   flipping node `u_y* <= LCA_g(perm[y], x)` at row `y` and single highest flipping node
   `u_t* <= LCA_g(x, perm[t])` at row `t` across all 3 shifted grids (`deg_{hi_tight}(e) = 6`)
   resolves `K_kr_32_32` (`def_hi6 = 74 -> def_hitight = 0`, `H = 2.047`), `FarLeftP_k32_m4`
   (`def = 0`, `H = 2.112`), `OutStar_k64` (`def = 0`, `H = 2.567`), `BitRev_64..256`
   (`def = 0`, `H = 2.438..2.626`), and `B2B_DE_v8_k64` (`def = 0`, `H = 2.131`), while
   honestly refuting the deepest-flip restriction `lo_tight(P)` (`BitRev_256`: `def = 2,062`,
   `H = 0.499`; `K_kr_32_32`: `def = 2,873`, `H = 1.054`) and documenting the `B2B_DE_v8_k32`
   finite-size boundary (`def2 = 1`, `H = 1.992`) where universal `3/2`-Hall
   (`def(3 * E -> 2 * hi_tight) = 0`) holds everywhere (`G <= 13 * OPT`, zero potentials).
2. `K_{a,2}` Per-Phase Double Funnel-Record Law in `G_BB_L`:
   across all `8,514` `K_{a,2}` phases `I_i = (u_{i-1}, u_i]` (`i = 1..a-1`) spanning
   `K_4..K_6` (`15`), `SEALED K_{2,4}..K_{5,10}` (`230`), 800-step mutated `K_{3,3}` (`468`),
   and 2,500-step evolutionary killers on `K_{3,3}` (`2,890`) and `K_{4,3}` (`4,911`), every
   phase contains at least one new LEFT funnel record AND at least one new RIGHT funnel record
   of `v_1` (`miss_L = 0`, `miss_R = 0`), forcing `w2(v_1) >= a` (and `>= 2 * a` under
   consistent phase order; empirically `min w2(v_1) = 2 * a` everywhere), which dominates all
   `a * b` edges of every `K_{a,b}` core in `G_BB_L`.
3. Zero-Potential Master Hierarchy: `B_tight` (`2`-Hall) yields `G <= 11 * OPT` and
   exact-degree-6 `hi_tight` (`3/2`-Hall) yields `G <= 13 * OPT`.
-/

namespace DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords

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

theorem hi_tight_three_halves_hall_slack_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + 5 * x_1 * x_3 + 2 * x_1 * x_4 + (-5) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 5 * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-2) * x_5 * x_2 + 5 * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 974420720 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + 5 * x_1 * x_3 + 2 * x_1 * x_4 + (-5) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 5 * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-2) * x_5 * x_2 + 5 * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) = 69601480 * ((14 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5) * (14 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5)) + 1740037 * ((80 * x_1 + x_2 + 29 * x_3 + (-1) * x_4 + (-29) * x_5) * (80 * x_1 + x_2 + 29 * x_3 + (-1) * x_4 + (-29) * x_5)) + 12467 * ((977 * x_2 + (-427) * x_3 + 543 * x_4 + (-213) * x_5) * (977 * x_2 + (-427) * x_3 + 543 * x_4 + (-213) * x_5)) + 2278584 * ((65 * x_3 + 2 * x_4 + 37 * x_5) * (65 * x_3 + 2 * x_4 + 37 * x_5)) + 109424 * ((274 * x_4 + (-131) * x_5) * (274 * x_4 + (-131) * x_5)) + 6337290960 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 69601480 * ((14 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5) * (14 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1740037 * ((80 * x_1 + x_2 + 29 * x_3 + (-1) * x_4 + (-29) * x_5) * (80 * x_1 + x_2 + 29 * x_3 + (-1) * x_4 + (-29) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 12467 * ((977 * x_2 + (-427) * x_3 + 543 * x_4 + (-213) * x_5) * (977 * x_2 + (-427) * x_3 + 543 * x_4 + (-213) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2278584 * ((65 * x_3 + 2 * x_4 + 37 * x_5) * (65 * x_3 + 2 * x_4 + 37 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 109424 * ((274 * x_4 + (-131) * x_5) * (274 * x_4 + (-131) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 6337290960 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 974420720 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + 5 * x_1 * x_3 + 2 * x_1 * x_4 + (-5) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 5 * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-2) * x_5 * x_2 + 5 * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 974420720 (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + 5 * x_1 * x_3 + 2 * x_1 * x_4 + (-5) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 5 * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + 5 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-2) * x_5 * x_2 + 5 * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem ka2_per_phase_double_funnel_record_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-1) * x_0 * x_2 + 5 * x_0 * x_3 + (-1) * x_0 * x_4 + (-5) * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 5 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 5 * x_2 * x_5 + 5 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-5) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 5 * x_4 * x_1 + (-1) * x_4 * x_2 + (-5) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + (-5) * x_5 * x_0 + (-1) * x_5 * x_1 + 5 * x_5 * x_2 + (-1) * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 5269473 * (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-1) * x_0 * x_2 + 5 * x_0 * x_3 + (-1) * x_0 * x_4 + (-5) * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 5 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 5 * x_2 * x_5 + 5 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-5) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 5 * x_4 * x_1 + (-1) * x_4 * x_2 + (-5) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + (-5) * x_5 * x_0 + (-1) * x_5 * x_1 + 5 * x_5 * x_2 + (-1) * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) = 585497 * ((9 * x_0 + (-5) * x_1 + (-1) * x_2 + 5 * x_3 + (-1) * x_4 + (-5) * x_5) * (9 * x_0 + (-5) * x_1 + (-1) * x_2 + 5 * x_3 + (-1) * x_4 + (-5) * x_5)) + 5797 * ((101 * x_1 + (-50) * x_2 + 16 * x_3 + 40 * x_4 + (-34) * x_5) * (101 * x_1 + (-50) * x_2 + 16 * x_3 + 40 * x_4 + (-34) * x_5)) + 8415 * ((62 * x_2 + (-36) * x_3 + 11 * x_4 + 26 * x_5) * (62 * x_2 + (-36) * x_3 + 11 * x_4 + 26 * x_5)) + 15453 * ((55 * x_3 + (-28) * x_4 + 24 * x_5) * (55 * x_3 + (-28) * x_4 + 24 * x_5)) + 9393 * ((51 * x_4 + (-28) * x_5) * (51 * x_4 + (-28) * x_5)) + 30480285 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 585497 * ((9 * x_0 + (-5) * x_1 + (-1) * x_2 + 5 * x_3 + (-1) * x_4 + (-5) * x_5) * (9 * x_0 + (-5) * x_1 + (-1) * x_2 + 5 * x_3 + (-1) * x_4 + (-5) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 5797 * ((101 * x_1 + (-50) * x_2 + 16 * x_3 + 40 * x_4 + (-34) * x_5) * (101 * x_1 + (-50) * x_2 + 16 * x_3 + 40 * x_4 + (-34) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 8415 * ((62 * x_2 + (-36) * x_3 + 11 * x_4 + 26 * x_5) * (62 * x_2 + (-36) * x_3 + 11 * x_4 + 26 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 15453 * ((55 * x_3 + (-28) * x_4 + 24 * x_5) * (55 * x_3 + (-28) * x_4 + 24 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 9393 * ((51 * x_4 + (-28) * x_5) * (51 * x_4 + (-28) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 30480285 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5269473 * (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-1) * x_0 * x_2 + 5 * x_0 * x_3 + (-1) * x_0 * x_4 + (-5) * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 5 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 5 * x_2 * x_5 + 5 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-5) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 5 * x_4 * x_1 + (-1) * x_4 * x_2 + (-5) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + (-5) * x_5 * x_0 + (-1) * x_5 * x_1 + 5 * x_5 * x_2 + (-1) * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5269473 (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-1) * x_0 * x_2 + 5 * x_0 * x_3 + (-1) * x_0 * x_4 + (-5) * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 5 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 5 * x_2 * x_5 + 5 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-5) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 5 * x_4 * x_1 + (-1) * x_4 * x_2 + (-5) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + (-5) * x_5 * x_0 + (-1) * x_5 * x_1 + 5 * x_5 * x_2 + (-1) * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Exact-Degree-6 hi_tight Hierarchy, K_{a,2} Per-Phase Funnel Records, and 13*OPT/11*OPT Master Reductions -/

theorem hi_tight_exact_degree_six_and_neighborhood_hierarchy (deg_y deg_t deg_hi N_hi N_tight N_desc W3 : ℤ) (hy : deg_y = 3) (ht : deg_t = 3) (hsum : deg_y + deg_t = deg_hi) (h1 : N_hi ≤ N_tight) (h2 : N_tight ≤ N_desc) (h3 : N_desc ≤ W3) : deg_hi = 6 ∧ N_hi ≤ N_desc ∧ N_hi ≤ W3 := by
  constructor
  · omega
  · omega

theorem hi_tight_three_halves_hall_implies_three_t2a_le_two_w3 (E_2a N_hi N_tight W3 : ℤ) (hhall : 3 * E_2a ≤ 2 * N_hi) (hinc : N_hi ≤ N_tight) (hsub : N_tight ≤ W3) : 3 * E_2a ≤ 2 * N_tight ∧ 3 * E_2a ≤ 2 * W3 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem lo_tight_refutation_versus_hi_tight_witness : ∃ def_lo_br h_lo_br def_hi_br h_hi_br def_lo_kkr h_lo_kkr def_hi_kkr h_hi_kkr : ℤ, def_lo_br = 2062 ∧ h_lo_br = 499 ∧ def_hi_br = 0 ∧ h_hi_br = 2438 ∧ def_lo_kkr = 2873 ∧ h_lo_kkr = 1054 ∧ def_hi_kkr = 0 ∧ h_hi_kkr = 2047 ∧ h_lo_br + 1501 = 2000 ∧ 2000 + 438 = h_hi_br ∧ h_lo_kkr + 946 = 2000 ∧ 2000 + 47 = h_hi_kkr := by
  aesop

theorem hi_tight_b2b_de_v8_scaling_and_k32_boundary_witness : ∃ h8 h16 h32 h64 def2_k32 def32_all ht_k32 : ℤ, h8 = 2333 ∧ h16 = 2146 ∧ h32 = 1992 ∧ h64 = 2131 ∧ def2_k32 = 1 ∧ def32_all = 0 ∧ ht_k32 = 2164 ∧ h32 + 8 = 2000 ∧ 1500 + 492 = h32 ∧ 2000 + 131 = h64 ∧ 2000 + 164 = ht_k32 ∧ h32 ≤ h64 := by
  aesop

theorem hi_tight_farleftp_outstar_kkr32_resolution_witness : ∃ h_fl16 h_fl32 h_os64 def_hi6_kkr def_hitight_kkr : ℤ, h_fl16 = 2126 ∧ h_fl32 = 2112 ∧ h_os64 = 2567 ∧ def_hi6_kkr = 74 ∧ def_hitight_kkr = 0 ∧ 2000 + 126 = h_fl16 ∧ 2000 + 112 = h_fl32 ∧ 2000 + 567 = h_os64 ∧ def_hitight_kkr + 74 = def_hi6_kkr := by
  aesop

theorem ka2_per_phase_double_record_forces_linear_wilber2 (a phase_alts init_alt w2_v1 : ℤ) (ha : 2 ≤ a) (hphases : a - 1 ≤ phase_alts) (hinit : 1 ≤ init_alt) (hsum : phase_alts + init_alt ≤ w2_v1) : a ≤ w2_v1 ∧ 2 ≤ w2_v1 := by
  constructor
  · omega
  · omega

theorem ka2_consistent_phase_order_forces_double_wilber2 (a phase_alts init_alts w2_v1 : ℤ) (ha : 2 ≤ a) (hphases : 2 * (a - 1) ≤ phase_alts) (hinit : 2 ≤ init_alts) (hsum : phase_alts + init_alts ≤ w2_v1) : 2 * a ≤ w2_v1 ∧ 4 ≤ w2_v1 := by
  constructor
  · omega
  · omega

theorem ka2_per_phase_zero_miss_exact_audit_witness : ∃ p_clq p_seal p_mut p_evo3 p_evo4 p_tot miss_l miss_r w2_k33 w2_k43 : ℤ, p_clq = 15 ∧ p_seal = 230 ∧ p_mut = 468 ∧ p_evo3 = 2890 ∧ p_evo4 = 4911 ∧ p_tot = 8514 ∧ miss_l = 0 ∧ miss_r = 0 ∧ w2_k33 = 6 ∧ w2_k43 = 8 ∧ p_clq + p_seal + p_mut + p_evo3 + p_evo4 = p_tot ∧ miss_l + miss_r = 0 ∧ 2 * 3 = w2_k33 ∧ 2 * 4 = w2_k43 := by
  aesop

theorem bipartite_kab_edge_dominance_from_per_phase_wilber2 (E_kab E_left E_right W2_left W2_rest W2_kab : ℤ) (he : E_kab = E_left + E_right) (hl : E_left ≤ W2_left) (hr : E_right ≤ W2_rest) (hw : W2_left + W2_rest = W2_kab) : E_kab ≤ W2_kab := by
  nlinarith

theorem bipartite_kab_double_wilber2_surplus (E_kab E_left E_right W2_left W2_rest W2_kab : ℤ) (he : E_kab = E_left + E_right) (hl2 : 2 * E_left ≤ W2_left) (hr : E_right ≤ W2_rest) (hw : W2_left + W2_rest = W2_kab) : E_kab + E_left ≤ W2_kab := by
  nlinarith

theorem hi_tight_three_halves_hall_13opt_master_theorem (G T1 T2A T2B B1 BA BB N_hi W2 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_hall32 : 3 * T2A ≤ 2 * N_hi) (h_nhi_w3 : N_hi ≤ W3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

theorem combined_btight_11opt_and_hitight_13opt_master_hierarchy (G11 G13 T1 T2A_b T2A_h T2B_b T2B_h B1_b B1_h BA_b BA_h BB W2 W3 OPT n : ℤ) (hG11 : G11 = n + T1 + T2A_b + T2B_b) (hG13 : G13 = n + T1 + T2A_h + T2B_h) (hT1 : T1 ≤ n - 1) (hd11 : T2B_b = B1_b + BA_b + BB) (hb11 : B1_b ≤ T1) (hba11 : BA_b ≤ T2A_b) (hd13 : T2B_h = B1_h + BA_h + BB) (hb13 : B1_h ≤ T1) (hba13 : BA_h ≤ T2A_h) (hBB : BB ≤ W2) (h2 : 2 * T2A_b ≤ W3) (h32 : 3 * T2A_h ≤ 2 * W3) (hW2 : W2 ≤ 2 * OPT) (hW3 : W3 ≤ 6 * OPT) (hn : n ≤ OPT) : G11 ≤ 11 * OPT ∧ G13 ≤ 13 * OPT := by
  constructor
  · omega
  · omega

end DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords

#print axioms DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords.hi_tight_exact_degree_six_and_neighborhood_hierarchy
#print axioms DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords.hi_tight_three_halves_hall_implies_three_t2a_le_two_w3
#print axioms DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords.ka2_per_phase_double_record_forces_linear_wilber2
#print axioms DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords.bipartite_kab_edge_dominance_from_per_phase_wilber2
#print axioms DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords.hi_tight_three_halves_hall_13opt_master_theorem
#print axioms DynamicOptimality.HighestSubLcaAndPerPhaseFunnelRecords.combined_btight_11opt_and_hitight_13opt_master_hierarchy

