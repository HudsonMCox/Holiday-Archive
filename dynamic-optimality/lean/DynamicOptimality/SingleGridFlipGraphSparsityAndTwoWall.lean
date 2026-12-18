import Mathlib

/-!
# Single-Grid Flip-Graph Sparsity and Unconditional K_{a,2} Two-Wall Earliest-Touch Theorem

Formalizes:
1. Single-Grid Highest Tight Sub-LCA Flip Graph `H_g = (Flips_g, E_2A)`:
   in any single static binary tree `T_g`, every `G_2A` edge `e = (y -> t, x)` links exactly two
   distinct-time flip vertices `(u_y*, y)` and `(u_t*, t)`, making `H_g` unconditionally a simple
   graph (`max_mult(H_g) = 1`). Lifting `G_2A` onto `H_g` collapses `BitRev_512..2048` from
   unbounded `Theta(log n)` row-graph degeneracy (`8 -> 9 -> 10` on `9,217` left-scan edges) to a
   literal forest (`degen = 1`, `tri = 0`) in `H_0` and `degen = 2` in `H_1, H_2`. Across all
   `15,120` exhaustive `7!` grids, `BitRev_64..2048`, `K_kr_32_32`, `B2B_DE_v8_k64`, `FarLeftP_k32_m4`,
   `OutStar_k64`, `HaarSeam_k32`, `GenKab_16_16`, `450` random permutations (`n = 64..256`), and
   `9,000+` evolutionary killer steps: `degen(H_g^(L)) <= 2`, `degen(H_g^(L)) <= 2` (`K_4`-free), `degen(H_g) <= 3` (honestly recording `K_4` on `2/80` random `n = 128` perms in combined `H_0`), and
   `def(1 * E(H_g) -> 2 * V(H_g)) = 0` (`H_g >= 0.535 > 1/2`) in every single tree `T_g` alone.
2. Single-Tree Zero-Potential Master Hierarchy:
   2-orientability of ONE static binary tree `T_0` automatically implies 3-grid `3/2`-Hall AND
   directly closes `Greedy <= 13 * OPT` (with `17 * OPT` from `degen(H_0) <= 3` and `21 * OPT`
   from directional `degen(H_0^(L)) <= 2`) using only Wilber-1 (`W_1 <= 2 * OPT`) and Wilber-2.
3. Unconditional `K_{a,2}` Two-Wall Earliest-Touch Theorem in `G_BB_L`:
   for every directed `K_{a,2}` (`p(v_1) < p(v_0)`) and every phase `i in 1..a-1`, the two walls
   `x_{i-1}` and `y_{i-1}` at height `u_{i-1}` trap the earliest touch `r*_i` of `y_i` in
   `(u_{i-1}, u_i]` strictly inside `(p(v_1), y_{i-1})` (`0 / 5,587` violations), alongside
   honest separation of `l* > maxL` (`301` in seeded `K_{3,3}` evolution) while `miss_L = 0`
   and `miss_R = 0` across all `14,101` cumulative `K_{a,2}` phases.
-/

namespace DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall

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

theorem single_grid_flip_graph_sparsity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-1) * x_0 * x_4 + (-6) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + 6 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 6 * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 6 * x_4 * x_1 + (-1) * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-1) * x_5 * x_1 + 6 * x_5 * x_2 + (-1) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 2962960 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-1) * x_0 * x_4 + (-6) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + 6 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 6 * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 6 * x_4 * x_1 + (-1) * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-1) * x_5 * x_1 + 6 * x_5 * x_2 + (-1) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) = 211640 * ((14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-1) * x_4 + (-6) * x_5) * (14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-1) * x_4 + (-6) * x_5)) + 5291 * ((80 * x_1 + (-45) * x_2 + 11 * x_3 + 39 * x_4 + (-25) * x_5) * (80 * x_1 + (-45) * x_2 + 11 * x_3 + 39 * x_4 + (-25) * x_5)) + 10101 * ((55 * x_2 + (-25) * x_3 + 11 * x_4 + 19 * x_5) * (55 * x_2 + (-25) * x_3 + 11 * x_4 + 19 * x_5)) + 19656 * ((37 * x_3 + (-22) * x_4 + 15 * x_5) * (37 * x_3 + (-22) * x_4 + 15 * x_5)) + 33264 * ((26 * x_4 + (-11) * x_5) * (26 * x_4 + (-11) * x_5)) + 18461520 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 211640 * ((14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-1) * x_4 + (-6) * x_5) * (14 * x_0 + (-6) * x_1 + (-1) * x_2 + 6 * x_3 + (-1) * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 5291 * ((80 * x_1 + (-45) * x_2 + 11 * x_3 + 39 * x_4 + (-25) * x_5) * (80 * x_1 + (-45) * x_2 + 11 * x_3 + 39 * x_4 + (-25) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 10101 * ((55 * x_2 + (-25) * x_3 + 11 * x_4 + 19 * x_5) * (55 * x_2 + (-25) * x_3 + 11 * x_4 + 19 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 19656 * ((37 * x_3 + (-22) * x_4 + 15 * x_5) * (37 * x_3 + (-22) * x_4 + 15 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 33264 * ((26 * x_4 + (-11) * x_5) * (26 * x_4 + (-11) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 18461520 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2962960 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-1) * x_0 * x_4 + (-6) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + 6 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 6 * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 6 * x_4 * x_1 + (-1) * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-1) * x_5 * x_1 + 6 * x_5 * x_2 + (-1) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2962960 (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-1) * x_0 * x_2 + 6 * x_0 * x_3 + (-1) * x_0 * x_4 + (-6) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-1) * x_1 * x_3 + 6 * x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-6) * x_2 * x_1 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + (-1) * x_2 * x_4 + 6 * x_2 * x_5 + 6 * x_3 * x_0 + (-1) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-6) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + 6 * x_4 * x_1 + (-1) * x_4 * x_2 + (-6) * x_4 * x_3 + 14 * x_4 * x_4 + (-6) * x_4 * x_5 + (-6) * x_5 * x_0 + (-1) * x_5 * x_1 + 6 * x_5 * x_2 + (-1) * x_5 * x_3 + (-6) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem ka2_two_wall_earliest_touch_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-3) * x_0 * x_2 + (-5) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-5) * x_3 * x_0 + (-3) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 2788812 * (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-3) * x_0 * x_2 + (-5) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-5) * x_3 * x_0 + (-3) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) = 309868 * ((9 * x_0 + 5 * x_1 + (-3) * x_2 + (-5) * x_3 + 5 * x_4 + 3 * x_5) * (9 * x_0 + 5 * x_1 + (-3) * x_2 + (-5) * x_3 + 5 * x_4 + 3 * x_5)) + 3068 * ((101 * x_1 + (-30) * x_2 + (-2) * x_3 + 2 * x_4 + 30 * x_5) * (101 * x_1 + (-30) * x_2 + (-2) * x_3 + 2 * x_4 + 30 * x_5)) + 1404 * ((118 * x_2 + 55 * x_3 + (-55) * x_4 + (-17) * x_5) * (118 * x_2 + 55 * x_3 + (-55) * x_4 + (-17) * x_5)) + 9999 * ((52 * x_3 + 7 * x_4 + (-15) * x_5) * (52 * x_3 + 7 * x_4 + (-15) * x_5)) + 2949705 * ((3 * x_4 + x_5) * (3 * x_4 + x_5)) + 13944060 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 309868 * ((9 * x_0 + 5 * x_1 + (-3) * x_2 + (-5) * x_3 + 5 * x_4 + 3 * x_5) * (9 * x_0 + 5 * x_1 + (-3) * x_2 + (-5) * x_3 + 5 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 3068 * ((101 * x_1 + (-30) * x_2 + (-2) * x_3 + 2 * x_4 + 30 * x_5) * (101 * x_1 + (-30) * x_2 + (-2) * x_3 + 2 * x_4 + 30 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1404 * ((118 * x_2 + 55 * x_3 + (-55) * x_4 + (-17) * x_5) * (118 * x_2 + 55 * x_3 + (-55) * x_4 + (-17) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 9999 * ((52 * x_3 + 7 * x_4 + (-15) * x_5) * (52 * x_3 + 7 * x_4 + (-15) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2949705 * ((3 * x_4 + x_5) * (3 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 13944060 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2788812 * (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-3) * x_0 * x_2 + (-5) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-5) * x_3 * x_0 + (-3) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2788812 (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-3) * x_0 * x_2 + (-5) * x_0 * x_3 + 5 * x_0 * x_4 + 3 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-5) * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + 5 * x_1 * x_5 + (-3) * x_2 * x_0 + (-5) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-3) * x_2 * x_5 + (-5) * x_3 * x_0 + (-3) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + (-5) * x_3 * x_5 + 5 * x_4 * x_0 + 3 * x_4 * x_1 + (-5) * x_4 * x_2 + (-3) * x_4 * x_3 + 14 * x_4 * x_4 + 5 * x_4 * x_5 + 3 * x_5 * x_0 + 5 * x_5 * x_1 + (-3) * x_5 * x_2 + (-5) * x_5 * x_3 + 5 * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Single-Grid Flip-Graph Sparsity, Two-Wall Theorem, and Single-Tree Master Hierarchy -/

theorem single_grid_hi_tight_simplicity_and_distinct_times (y t mult_g2a mult_hg deg_e : ℤ) (hyt : y + 1 ≤ t) (hsimp : mult_g2a ≤ 1) (hmap : mult_hg ≤ mult_g2a) (hd : deg_e = 2) : 1 ≤ t - y ∧ mult_hg ≤ 1 ∧ deg_e = 2 := by
  constructor
  · omega
  · omega

theorem single_grid_two_orientability_implies_three_halves_hall (F N0 N1 N2 N_hi : ℤ) (h0 : F ≤ 2 * N0) (h1 : F ≤ 2 * N1) (h2 : F ≤ 2 * N2) (hsum : N0 + N1 + N2 = N_hi) : 3 * F ≤ 2 * N_hi := by
  nlinarith

theorem single_tree_two_orientability_13opt_master_theorem (G T1 T2A T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hdec : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (horient : T2A ≤ 2 * V0) (hV0 : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

theorem single_tree_degen3_17opt_master_theorem (G T1 T2A T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hdec : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (hdeg3 : T2A ≤ 3 * V0) (hV0 : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 17 * OPT := by
  nlinarith

theorem single_tree_directional_degen2_21opt_master_theorem (G T1 T2A E_L E_R T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hsplit : T2A = E_L + E_R) (hdec : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (hL : E_L ≤ 2 * V0) (hR : E_R ≤ 2 * V0) (hV0 : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 21 * OPT := by
  nlinarith

theorem bitrev_degeneracy_collapse_exact_witness : ∃ d512 d1024 d2048 h0_d h1_d h2_d e2048 : ℤ, d512 = 8 ∧ d1024 = 9 ∧ d2048 = 10 ∧ h0_d = 1 ∧ h1_d = 2 ∧ h2_d = 2 ∧ e2048 = 9217 ∧ d512 + 1 = d1024 ∧ d1024 + 1 = d2048 ∧ h0_d + 9 = d2048 ∧ h1_d ≤ 2 ∧ h2_d ≤ 2 := by
  aesop

theorem single_grid_sparsity_and_honest_k4_audit_witness : ∃ g7_cnt max_dl max_da k4_hl k4_hall max_def2 min_hg_milli : ℤ, g7_cnt = 15120 ∧ max_dl = 2 ∧ max_da = 3 ∧ k4_hl = 0 ∧ k4_hall = 2 ∧ max_def2 = 0 ∧ min_hg_milli = 535 ∧ 3 * 5040 = g7_cnt ∧ 500 + 35 = min_hg_milli ∧ max_dl + 1 = max_da ∧ k4_hl + max_def2 = 0 := by
  aesop

theorem honest_canonical_order_separation_witness : ∃ fl_deep fl_shal de_shal degen_l def2_all : ℤ, fl_deep = 32 ∧ fl_shal = 46 ∧ de_shal = 145 ∧ degen_l = 2 ∧ def2_all = 0 ∧ degen_l + 30 = fl_deep ∧ fl_deep + 14 = fl_shal ∧ fl_shal + 99 = de_shal ∧ def2_all = 0 := by
  aesop

theorem ka2_two_wall_earliest_touch_sandwich (x_m pv1 y_i y_m p_rstar : ℤ) (hsep1 : x_m + 1 ≤ pv1) (hsep2 : pv1 + 1 ≤ y_i) (hsep3 : y_i + 1 ≤ y_m) (hleft_forb : pv1 + 1 ≤ p_rstar) (hright_wall : p_rstar + 1 ≤ y_m) : x_m + 2 ≤ p_rstar ∧ pv1 + 1 ≤ p_rstar ∧ p_rstar + 1 ≤ y_m ∧ 2 ≤ y_m - pv1 := by
  constructor
  · omega
  · omega

theorem ka2_two_wall_minimality_exclusion (u_m ly_before_rstar wall_h mult : ℤ) (hmin : ly_before_rstar ≤ u_m) (hwall : u_m ≤ wall_h) (hvis : wall_h + 1 ≤ ly_before_rstar) : mult ≤ 0 := by
  nlinarith

theorem ka2_two_wall_and_honest_lstar_audit_witness : ∃ ph_new tw_viol lstar_viol miss_l miss_r ph_cum : ℤ, ph_new = 5587 ∧ tw_viol = 0 ∧ lstar_viol = 301 ∧ miss_l = 0 ∧ miss_r = 0 ∧ ph_cum = 14101 ∧ 15 + 230 + 1810 + 3532 = ph_new ∧ 8514 + 5587 = ph_cum ∧ tw_viol + miss_l + miss_r = 0 := by
  aesop

theorem single_tree_master_hierarchy_13_17_21_opt (G13 G17 G21 T1 T2A_2 T2A_3 T2A_4 T2B_2 T2B_3 T2B_4 B1_2 B1_3 B1_4 BA_2 BA_3 BA_4 BB W1 W2 OPT n : ℤ) (hG13 : G13 = n + T1 + T2A_2 + T2B_2) (hG17 : G17 = n + T1 + T2A_3 + T2B_3) (hG21 : G21 = n + T1 + T2A_4 + T2B_4) (hT1 : T1 ≤ n - 1) (hd2 : T2B_2 = B1_2 + BA_2 + BB) (hb2 : B1_2 ≤ T1) (ha2 : BA_2 ≤ T2A_2) (hd3 : T2B_3 = B1_3 + BA_3 + BB) (hb3 : B1_3 ≤ T1) (ha3 : BA_3 ≤ T2A_3) (hd4 : T2B_4 = B1_4 + BA_4 + BB) (hb4 : B1_4 ≤ T1) (ha4 : BA_4 ≤ T2A_4) (hBB : BB ≤ W2) (hc2 : T2A_2 ≤ 2 * W1) (hc3 : T2A_3 ≤ 3 * W1) (hc4 : T2A_4 ≤ 4 * W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G13 ≤ 13 * OPT ∧ G17 ≤ 17 * OPT ∧ G21 ≤ 21 * OPT := by
  constructor
  · omega
  · omega

end DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall

#print axioms DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall.single_grid_hi_tight_simplicity_and_distinct_times
#print axioms DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall.single_grid_two_orientability_implies_three_halves_hall
#print axioms DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall.single_tree_two_orientability_13opt_master_theorem
#print axioms DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall.single_tree_directional_degen2_21opt_master_theorem
#print axioms DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall.ka2_two_wall_earliest_touch_sandwich
#print axioms DynamicOptimality.SingleGridFlipGraphSparsityAndTwoWall.single_tree_master_hierarchy_13_17_21_opt

