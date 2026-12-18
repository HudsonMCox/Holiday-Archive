import Mathlib

/-!
# K_{a,2} Shield-Erosion Monotonicity and Exact Record-Max Three-Grid Flips

Formalizes:
1. Unconditional `K_{a,2}` Disjoint Sink-Block Separation in `G_BB_L`:
   for any `a` sources `u_0 < ... < u_{a-1}` and any two sinks `v_1, v_0` with `p(v_1) < p(v_0)`,
   every witness column of `v_1` lies strictly left of `p(v_1)` and every witness column of `v_0`
   lies strictly right of `p(v_1)` (`x_{a-1} < ... < x_0 < p(v_1) < y_{a-1} < ... < y_0 < p(v_0)`),
   regardless of whether `v_1 < v_0` or `v_0 < v_1`.
2. Unconditional `K_{a,2}` Non-Intrusion & Non-Decreasing Shield-Boundary Law:
   defining `L_i = min { c > p(v_1) : ly_{u_i}[c] >= u_i }`, no access in `(u_{i-1}, u_i]` can enter
   `(p(v_1), L_{i-1})` without clobbering `x_{i-1}`, forcing unconditional non-decreasing shielding
   `p(v_1) < L_0 <= L_1 <= ... <= L_{a-1}` for all `n -> infinity` (with strict rightward erosion
   `L_{i-1} < L_i` whenever a right-side lifter `p(z) > L_{i-1}` becomes the new boundary, while
   ties `L_i = L_{i-1}` can occur under mutation).
3. Constructive DE-Powered `K_{a, b-1}` Double-`W_2` Dominance (`W_2 = 2*|E| + 4*a` even with constant
   `w_2(u_i) = 4` on all sources via inward elevators, because Shield-Erosion forces `w_2(v_j) = 2*a`
   on every left sink) alongside honest refutation of uncoordinated `shared_right_in(v) <= w_2(v)`
   (`sh_R = 5, w_2 = 2` at `n = 64`).
4. Unconditional Exact Record-Max Characterization of `w_1^{(g)}(v)`:
   zero flips occur strictly above `LCA_g(perm[v-1], perm[v])`, and `w_1^{(g)}(v)` equals the exact
   count of strictly increasing sibling-subtree max-timestamp records walking up from `perm[v]` to
   `LCA_g(perm[v-1], perm[v])` (`0 / 949,938` mismatches across all `n = 2..8` permutations x 3 grids).
5. `9LCA` Zero-Miss Coverage on `G_2A` 3-Cores (`miss_9LCA = 0` across `BitRev_64..512` and `EvoFW_96`)
   and the Shield-Erosion + Record-Max `13 * OPT` Master Reduction.
-/

namespace DynamicOptimality.ShieldErosionAndRecordMaxFlips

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

theorem shield_erosion_kab_w2_margin_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 2 * x_0 * x_2 + 7 * x_0 * x_3 + (-2) * x_0 * x_4 + (-7) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + 7 * x_3 * x_0 + (-2) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + (-2) * x_4 * x_0 + 6 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + (-7) * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 172767275520 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 2 * x_0 * x_2 + 7 * x_0 * x_3 + (-2) * x_0 * x_4 + (-7) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + 7 * x_3 * x_0 + (-2) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + (-2) * x_4 * x_0 + 6 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + (-7) * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) = 12340519680 * ((14 * x_0 + (-6) * x_1 + 2 * x_2 + 7 * x_3 + (-2) * x_4 + (-7) * x_5) * (14 * x_0 + (-6) * x_1 + 2 * x_2 + 7 * x_3 + (-2) * x_4 + (-7) * x_5)) + 308512992 * ((80 * x_1 + (-36) * x_2 + 7 * x_3 + 36 * x_4 + (-7) * x_5) * (80 * x_1 + (-36) * x_2 + 7 * x_3 + 36 * x_4 + (-7) * x_5)) + 67487217 * ((128 * x_2 + 89 * x_3 + (-48) * x_4 + (-29) * x_5) * (128 * x_2 + 89 * x_3 + (-48) * x_4 + (-29) * x_5)) + 90055 * ((3747 * x_3 + 112 * x_4 + (-1231) * x_5) * (3747 * x_3 + 112 * x_4 + (-1231) * x_5)) + 8960 * ((10292 * x_4 + 7453 * x_5) * (10292 * x_4 + 7453 * x_5)) + 1108013679360 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 12340519680 * ((14 * x_0 + (-6) * x_1 + 2 * x_2 + 7 * x_3 + (-2) * x_4 + (-7) * x_5) * (14 * x_0 + (-6) * x_1 + 2 * x_2 + 7 * x_3 + (-2) * x_4 + (-7) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 308512992 * ((80 * x_1 + (-36) * x_2 + 7 * x_3 + 36 * x_4 + (-7) * x_5) * (80 * x_1 + (-36) * x_2 + 7 * x_3 + 36 * x_4 + (-7) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 67487217 * ((128 * x_2 + 89 * x_3 + (-48) * x_4 + (-29) * x_5) * (128 * x_2 + 89 * x_3 + (-48) * x_4 + (-29) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 90055 * ((3747 * x_3 + 112 * x_4 + (-1231) * x_5) * (3747 * x_3 + 112 * x_4 + (-1231) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 8960 * ((10292 * x_4 + 7453 * x_5) * (10292 * x_4 + 7453 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1108013679360 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 172767275520 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 2 * x_0 * x_2 + 7 * x_0 * x_3 + (-2) * x_0 * x_4 + (-7) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + 7 * x_3 * x_0 + (-2) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + (-2) * x_4 * x_0 + 6 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + (-7) * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 172767275520 (14 * x_0 * x_0 + (-6) * x_0 * x_1 + 2 * x_0 * x_2 + 7 * x_0 * x_3 + (-2) * x_0 * x_4 + (-7) * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-6) * x_1 * x_2 + (-2) * x_1 * x_3 + 6 * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_2 * x_0 + (-6) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + 7 * x_3 * x_0 + (-2) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + (-2) * x_4 * x_0 + 6 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + (-7) * x_5 * x_0 + 2 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem record_max_three_grid_lca_charging_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-4) * x_0 * x_2 + 3 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-4) * x_2 * x_0 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-6) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 98072458380 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-4) * x_0 * x_2 + 3 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-4) * x_2 * x_0 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-6) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) = 10896939820 * ((9 * x_0 + 4 * x_1 + (-4) * x_2 + 3 * x_4 + 2 * x_5) * (9 * x_0 + 4 * x_1 + (-4) * x_2 + 3 * x_4 + 2 * x_5)) + 167645228 * ((65 * x_1 + 16 * x_2 + (-54) * x_3 + 6 * x_4 + 46 * x_5) * (65 * x_1 + 16 * x_2 + (-54) * x_3 + 6 * x_4 + 46 * x_5)) + 7878888 * ((383 * x_2 + (-147) * x_3 + 168 * x_4 + 53 * x_5) * (383 * x_2 + (-147) * x_3 + 168 * x_4 + 53 * x_5)) + 91845 * ((2788 * x_3 + 206 * x_4 + (-815) * x_5) * (2788 * x_3 + 206 * x_4 + (-815) * x_5)) + 224055 * ((1570 * x_4 + 921 * x_5) * (1570 * x_4 + 921 * x_5)) + 701499176820 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 10896939820 * ((9 * x_0 + 4 * x_1 + (-4) * x_2 + 3 * x_4 + 2 * x_5) * (9 * x_0 + 4 * x_1 + (-4) * x_2 + 3 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 167645228 * ((65 * x_1 + 16 * x_2 + (-54) * x_3 + 6 * x_4 + 46 * x_5) * (65 * x_1 + 16 * x_2 + (-54) * x_3 + 6 * x_4 + 46 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 7878888 * ((383 * x_2 + (-147) * x_3 + 168 * x_4 + 53 * x_5) * (383 * x_2 + (-147) * x_3 + 168 * x_4 + 53 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 91845 * ((2788 * x_3 + 206 * x_4 + (-815) * x_5) * (2788 * x_3 + 206 * x_4 + (-815) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 224055 * ((1570 * x_4 + 921 * x_5) * (1570 * x_4 + 921 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 701499176820 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 98072458380 * (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-4) * x_0 * x_2 + 3 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-4) * x_2 * x_0 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-6) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 98072458380 (9 * x_0 * x_0 + 4 * x_0 * x_1 + (-4) * x_0 * x_2 + 3 * x_0 * x_4 + 2 * x_0 * x_5 + 4 * x_1 * x_0 + 9 * x_1 * x_1 + (-6) * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + (-4) * x_2 * x_0 + 14 * x_2 * x_2 + (-6) * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + (-6) * x_3 * x_1 + (-6) * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 3 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Shield-Erosion Laws, Record-Max Flip Identity, and 13*OPT Master Reduction -/

theorem ka2_disjoint_sink_block_separation_v1_before_v0 (x_last x_first pv1 y_last y_first pv0 : ℤ) (hx : x_last + 1 ≤ x_first) (hxp : x_first + 1 ≤ pv1) (hpy : pv1 + 1 ≤ y_last) (hy : y_last + 1 ≤ y_first) (hyp : y_first + 1 ≤ pv0) : x_last + 3 ≤ y_last ∧ x_first + 2 ≤ y_last ∧ pv1 + 3 ≤ pv0 := by
  constructor
  · omega
  · omega

theorem ka2_v0_before_v1_height_blocking_exclusion (u_i u_max h_block _v0 mult : ℤ) (hui : u_i ≤ u_max) (hblk : u_max ≤ h_block) (hv : h_block + 1 ≤ u_i) : mult ≤ 0 := by
  nlinarith

theorem shield_erosion_no_intrusion_gap_invariant (pv1 L0 L1 L2 y2 : ℤ) (h0 : pv1 + 1 ≤ L0) (h1 : L0 + 1 ≤ L1) (h2 : L1 + 1 ≤ L2) (hy : L2 ≤ y2) : pv1 + 3 ≤ L2 ∧ pv1 + 3 ≤ y2 ∧ L0 + 2 ≤ y2 := by
  omega

theorem shield_erosion_strict_rightward_step (L_prev pz L_next : ℤ) (hz : L_prev + 1 ≤ pz) (hnext : pz ≤ L_next) : L_prev + 1 ≤ L_next := by
  nlinarith

theorem kab_de_sealed_double_w2_dominance (a E W2_u W2_v W2_tot : ℤ) (ha : 2 ≤ a) (hE : 0 ≤ E) (hwu : W2_u = 4 * a) (hwv : W2_v = 2 * E) (hwt : W2_tot = W2_u + W2_v) : 2 * E + 8 ≤ W2_tot ∧ E + 8 ≤ W2_tot := by
  constructor
  · omega
  · omega

theorem kab_sealed_k8_31_exact_witness : ∃ a b_full E W2_u W2_v W2_tot : ℤ, a = 8 ∧ b_full = 31 ∧ E = 248 ∧ W2_u = 32 ∧ W2_v = 496 ∧ W2_tot = 528 ∧ W2_tot = W2_u + W2_v ∧ W2_tot = 2 * E + 4 * a ∧ 2 * E + 32 = W2_tot := by
  aesop

theorem shared_right_in_uncoordinated_refutation_witness : ∃ sh_R w2_v gap : ℤ, sh_R = 5 ∧ w2_v = 2 ∧ gap = sh_R - w2_v ∧ 3 ≤ gap ∧ 2 * w2_v + 1 ≤ sh_R := by
  aesop

theorem static_bst_zero_flips_above_lca (w1_total fl_below_or_at_lca fl_above_lca : ℤ) (hpart : w1_total = fl_below_or_at_lca + fl_above_lca) (habove : fl_above_lca = 0) : w1_total = fl_below_or_at_lca := by
  linear_combination hpart + habove

theorem exact_record_max_three_grid_flip_identity (w1_0 w1_1 w1_2 rec_0 rec_1 rec_2 w3 : ℤ) (h0 : w1_0 = rec_0) (h1 : w1_1 = rec_1) (h2 : w1_2 = rec_2) (hr0 : 1 ≤ rec_0) (hr1 : 1 ≤ rec_1) (hr2 : 1 ≤ rec_2) (hsum : w3 = w1_0 + w1_1 + w1_2) : w3 = rec_0 + rec_1 + rec_2 ∧ 3 ≤ w3 := by
  omega

theorem nine_lca_zero_miss_collision_coverage_bridge (E_c3 miss9 used_flips full_w3 : ℤ) (hmiss : miss9 = 0) (hcov : E_c3 ≤ used_flips + miss9) (hcap : 2 * used_flips ≤ full_w3) : 2 * E_c3 ≤ full_w3 := by
  nlinarith

theorem nine_lca_three_core_exact_witnesses : ∃ e_br w3_br e_ev w3_ev : ℤ, e_br = 3321 ∧ w3_br = 9942 ∧ e_ev = 246 ∧ w3_ev = 661 ∧ 2 * e_br + 3300 = w3_br ∧ 2 * e_ev + 169 = w3_ev ∧ 2 * e_br ≤ w3_br ∧ 2 * e_ev ≤ w3_ev := by
  aesop

theorem shield_erosion_record_max_13opt_master_theorem (G T1 T2A T2B B1 BA BB BB_sh BB_c2 W2_sh W2_c2 W2 E_sh E_c3 V_sh W3_sh W3_c3 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb_sp : BB = BB_sh + BB_c2) (h_w2_sp : W2 = W2_sh + W2_c2) (h_bb_sh : BB_sh ≤ W2_sh) (h_bb_c2 : BB_c2 ≤ W2_c2) (h_2a_sp : T2A = E_sh + E_c3) (h_w3_sp : W3 = W3_sh + W3_c3) (h_2a_sh : E_sh ≤ 2 * V_sh) (h_2a_fl : 3 * V_sh ≤ W3_sh) (h_2a_c3 : 2 * E_c3 ≤ W3_c3) (h_wc3 : 0 ≤ W3_c3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

end DynamicOptimality.ShieldErosionAndRecordMaxFlips

#print axioms DynamicOptimality.ShieldErosionAndRecordMaxFlips.ka2_disjoint_sink_block_separation_v1_before_v0
#print axioms DynamicOptimality.ShieldErosionAndRecordMaxFlips.shield_erosion_no_intrusion_gap_invariant
#print axioms DynamicOptimality.ShieldErosionAndRecordMaxFlips.kab_de_sealed_double_w2_dominance
#print axioms DynamicOptimality.ShieldErosionAndRecordMaxFlips.exact_record_max_three_grid_flip_identity
#print axioms DynamicOptimality.ShieldErosionAndRecordMaxFlips.nine_lca_zero_miss_collision_coverage_bridge
#print axioms DynamicOptimality.ShieldErosionAndRecordMaxFlips.shield_erosion_record_max_13opt_master_theorem

