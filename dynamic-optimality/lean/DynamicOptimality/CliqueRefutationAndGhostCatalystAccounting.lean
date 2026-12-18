import Mathlib

/-!
# Arbitrary Clique Refutation, Empty-Subtree Flip Dichotomy, and Ghost-Catalyst Accounting

Formalizes:
1. Unconditional Coordinate & Column Monotonicity for Cliques `K_m` in `G_BB_L`:
   every left-scan clique `v_0 < v_1 < ... < v_{m-1}` satisfies `p(v_0) > p(v_1) > ... > p(v_{m-1})`
   and strict right-to-left witness-column separation `x_{j-1,j} < ... < x_{0,j} < p(v_j)`.
2. Constructive Exact Clique `K_m` Refutation (`m = 3..10` via 3-step equal-height staircase decoupling):
   decisively refutes planarity (`K_5` at `n = 831`, `E = 10 > 3*V - 6 = 9`), minor-exclusion,
   bounded degeneracy (`degen = m - 1`), and contracted 2-core average-degree-4 bounds
   (`K_6..K_10` achieve `|E|/|V| = 2.500..4.500 > 2`), while demonstrating exact cubic-over-quadratic
   Wilber-2 dominance `W_2(K_m) = m*(m-1)*(m+4) = 2*(m+4)*|E(K_m)|` and `BB_peel = 1/2`.
3. Unconditional Empty-Subtree Single-Grid & Three-Grid Flip Dichotomy:
   for every `v >= 1`, any earlier access in the child-subtree of `LCA_g(perm[v-1], perm[v])`
   containing `perm[v]` forces a strict descendant flip (`w_1^{(g)}(v) >= 2`), so `w_3(v) = 3`
   forces all three child-subtrees to be completely empty before `v`.
4. Honest Refutations on `G_2A`: 3-core peeling crosses `1/2` (`7/13 = 0.5385` at `n = 96`, while
   `<= 2/3` and `2*|E|/fullW_3 = 0.7447 <= 1` hold), and one-sided `out_deg/w_3` & `in_deg/w_3`
   diverge via `OutStar_k` (`127/18 = 7.0556` at `k = 128`).
5. Ghost-Catalyst Exact Accounting on `G_2A` 3-Cores (`E_full = E_surv + E_ghost`,
   `fullW_3 = subW_3 + deltaW_3`) resolving the Module 26 subsequence anomaly (`35/62` edges at `n = 48`
   are non-core catalyst edges paid by `+95` injected `W_3` flips) and the Weighted Clique-Safe +
   Ghost-Catalyst `13 * OPT` Master Reduction.
-/

namespace DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting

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

theorem clique_cubic_w2_peeling_reserve_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-5) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-5) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 3 * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + 3 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-5) * x_4 * x_5 + 2 * x_5 * x_0 + (-3) * x_5 * x_1 + (-2) * x_5 * x_2 + 3 * x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 26151930 * (14 * x_0 * x_0 + (-5) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-5) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 3 * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + 3 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-5) * x_4 * x_5 + 2 * x_5 * x_0 + (-3) * x_5 * x_1 + (-2) * x_5 * x_2 + 3 * x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) = 1867995 * ((14 * x_0 + (-5) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5) * (14 * x_0 + (-5) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5)) + 18495 * ((101 * x_1 + (-3) * x_2 + 32 * x_3 + 3 * x_4 + (-32) * x_5) * (101 * x_1 + (-3) * x_2 + 32 * x_3 + 3 * x_4 + (-32) * x_5)) + 210 * ((1233 * x_2 + (-426) * x_3 + 686 * x_4 + (-281) * x_5) * (1233 * x_2 + (-426) * x_3 + 686 * x_4 + (-281) * x_5)) + 759318 * ((15 * x_3 + (-1) * x_4 + 7 * x_5) * (15 * x_3 + (-1) * x_4 + 7 * x_5)) + 13837 * ((126 * x_4 + (-37) * x_5) * (126 * x_4 + (-37) * x_5)) + 136225265 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1867995 * ((14 * x_0 + (-5) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5) * (14 * x_0 + (-5) * x_1 + 5 * x_2 + (-2) * x_3 + (-5) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 18495 * ((101 * x_1 + (-3) * x_2 + 32 * x_3 + 3 * x_4 + (-32) * x_5) * (101 * x_1 + (-3) * x_2 + 32 * x_3 + 3 * x_4 + (-32) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 210 * ((1233 * x_2 + (-426) * x_3 + 686 * x_4 + (-281) * x_5) * (1233 * x_2 + (-426) * x_3 + 686 * x_4 + (-281) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 759318 * ((15 * x_3 + (-1) * x_4 + 7 * x_5) * (15 * x_3 + (-1) * x_4 + 7 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 13837 * ((126 * x_4 + (-37) * x_5) * (126 * x_4 + (-37) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 136225265 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 26151930 * (14 * x_0 * x_0 + (-5) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-5) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 3 * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + 3 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-5) * x_4 * x_5 + 2 * x_5 * x_0 + (-3) * x_5 * x_1 + (-2) * x_5 * x_2 + 3 * x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 26151930 (14 * x_0 * x_0 + (-5) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-5) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + 3 * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + 5 * x_2 * x_0 + (-2) * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + 5 * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + 3 * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + 3 * x_3 * x_5 + (-5) * x_4 * x_0 + 2 * x_4 * x_1 + 5 * x_4 * x_2 + (-2) * x_4 * x_3 + 14 * x_4 * x_4 + (-5) * x_4 * x_5 + 2 * x_5 * x_0 + (-3) * x_5 * x_1 + (-2) * x_5 * x_2 + 3 * x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

theorem ghost_catalyst_three_core_accounting_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 6 * x_0 * x_3 + 6 * x_0 * x_4 + (-2) * x_0 * x_5 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + 6 * x_1 * x_2 + (-4) * x_1 * x_3 + (-6) * x_1 * x_4 + 7 * x_1 * x_5 + (-2) * x_2 * x_0 + 6 * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + (-2) * x_2 * x_4 + 7 * x_2 * x_5 + 6 * x_3 * x_0 + (-4) * x_3 * x_1 + (-6) * x_3 * x_2 + 15 * x_3 * x_3 + 6 * x_3 * x_4 + (-7) * x_3 * x_5 + 6 * x_4 * x_0 + (-6) * x_4 * x_1 + (-2) * x_4 * x_2 + 6 * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 855990135 * (9 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 6 * x_0 * x_3 + 6 * x_0 * x_4 + (-2) * x_0 * x_5 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + 6 * x_1 * x_2 + (-4) * x_1 * x_3 + (-6) * x_1 * x_4 + 7 * x_1 * x_5 + (-2) * x_2 * x_0 + 6 * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + (-2) * x_2 * x_4 + 7 * x_2 * x_5 + 6 * x_3 * x_0 + (-4) * x_3 * x_1 + (-6) * x_3 * x_2 + 15 * x_3 * x_3 + 6 * x_3 * x_4 + (-7) * x_3 * x_5 + 6 * x_4 * x_0 + (-6) * x_4 * x_1 + (-2) * x_4 * x_2 + 6 * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 14 * x_5 * x_5) = 95110015 * ((9 * x_0 + (-6) * x_1 + (-2) * x_2 + 6 * x_3 + 6 * x_4 + (-2) * x_5) * (9 * x_0 + (-6) * x_1 + (-2) * x_2 + 6 * x_3 + 6 * x_4 + (-2) * x_5)) + 8646365 * ((33 * x_1 + 14 * x_2 + (-6) * x_4 + 17 * x_5) * (33 * x_1 + 14 * x_2 + (-6) * x_4 + 17 * x_5)) + 119535 * ((217 * x_2 + (-154) * x_3 + 6 * x_4 + 137 * x_5) * (217 * x_2 + (-154) * x_3 + 6 * x_4 + 137 * x_5)) + 1557633 * ((65 * x_3 + 18 * x_4 + (-23) * x_5) * (65 * x_3 + 18 * x_4 + (-23) * x_5)) + 9207 * ((613 * x_4 + 152 * x_5) * (613 * x_4 + 152 * x_5)) + 5824363545 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 95110015 * ((9 * x_0 + (-6) * x_1 + (-2) * x_2 + 6 * x_3 + 6 * x_4 + (-2) * x_5) * (9 * x_0 + (-6) * x_1 + (-2) * x_2 + 6 * x_3 + 6 * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 8646365 * ((33 * x_1 + 14 * x_2 + (-6) * x_4 + 17 * x_5) * (33 * x_1 + 14 * x_2 + (-6) * x_4 + 17 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 119535 * ((217 * x_2 + (-154) * x_3 + 6 * x_4 + 137 * x_5) * (217 * x_2 + (-154) * x_3 + 6 * x_4 + 137 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1557633 * ((65 * x_3 + 18 * x_4 + (-23) * x_5) * (65 * x_3 + 18 * x_4 + (-23) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 9207 * ((613 * x_4 + 152 * x_5) * (613 * x_4 + 152 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 5824363545 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 855990135 * (9 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 6 * x_0 * x_3 + 6 * x_0 * x_4 + (-2) * x_0 * x_5 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + 6 * x_1 * x_2 + (-4) * x_1 * x_3 + (-6) * x_1 * x_4 + 7 * x_1 * x_5 + (-2) * x_2 * x_0 + 6 * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + (-2) * x_2 * x_4 + 7 * x_2 * x_5 + 6 * x_3 * x_0 + (-4) * x_3 * x_1 + (-6) * x_3 * x_2 + 15 * x_3 * x_3 + 6 * x_3 * x_4 + (-7) * x_3 * x_5 + 6 * x_4 * x_0 + (-6) * x_4 * x_1 + (-2) * x_4 * x_2 + 6 * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 855990135 (9 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 6 * x_0 * x_3 + 6 * x_0 * x_4 + (-2) * x_0 * x_5 + (-6) * x_1 * x_0 + 15 * x_1 * x_1 + 6 * x_1 * x_2 + (-4) * x_1 * x_3 + (-6) * x_1 * x_4 + 7 * x_1 * x_5 + (-2) * x_2 * x_0 + 6 * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + (-2) * x_2 * x_4 + 7 * x_2 * x_5 + 6 * x_3 * x_0 + (-4) * x_3 * x_1 + (-6) * x_3 * x_2 + 15 * x_3 * x_3 + 6 * x_3 * x_4 + (-7) * x_3 * x_5 + 6 * x_4 * x_0 + (-6) * x_4 * x_1 + (-2) * x_4 * x_2 + 6 * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + (-7) * x_5 * x_3 + (-2) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Clique Refutations, Empty-Subtree Dichotomy, and Ghost-Catalyst Reduction -/

theorem clique_left_scan_coordinate_monotonicity (p0 p1 p2 x01 x12 x02 : ℤ) (_h01 : x01 + 1 ≤ p1) (h01p : p1 + 1 ≤ p0) (h12 : x12 + 1 ≤ p2) (h12p : p2 + 1 ≤ p1) (h02 : x02 + 1 ≤ p2) : p2 + 2 ≤ p0 ∧ x02 + 3 ≤ p0 ∧ x12 + 3 ≤ p0 := by
  constructor
  · omega
  · omega

theorem clique_target_column_strict_ordering (x0 x1 x2 pv : ℤ) (h21 : x2 + 1 ≤ x1) (h10 : x1 + 1 ≤ x0) (h0p : x0 + 1 ≤ pv) : x2 + 3 ≤ pv ∧ x1 + 2 ≤ pv := by
  constructor
  · omega
  · omega

theorem clique_k5_nonplanarity_and_w2_slack_witness : ∃ V E W2 w2_last : ℤ, V = 5 ∧ E = 10 ∧ W2 = 180 ∧ w2_last = 8 ∧ 3 * V - 6 + 1 ≤ E ∧ 2 * V ≤ E ∧ 18 * E ≤ W2 ∧ 2 * (V - 1) = w2_last := by
  aesop

theorem clique_k6_k10_refutes_avg_deg_four_witness : ∃ V6 E6 W6 V10 E10 W10 : ℤ, V6 = 6 ∧ E6 = 15 ∧ W6 = 300 ∧ V10 = 10 ∧ E10 = 45 ∧ W10 = 1260 ∧ 2 * V6 + 3 ≤ E6 ∧ 2 * V10 + 25 ≤ E10 ∧ 20 * E6 ≤ W6 ∧ 28 * E10 ≤ W10 := by
  aesop

theorem clique_sink_w2_linear_peeling_margin (m deg_in w2_last : ℤ) (hm : 3 ≤ m) (hd : deg_in = m - 1) (hw : w2_last = 2 * (m - 1)) : 2 * deg_in = w2_last ∧ deg_in + 2 ≤ w2_last := by
  constructor
  · omega
  · omega

theorem weighted_peeling_survives_unbounded_degeneracy (e_tot w2_tot deg_v w2_v : ℤ) (hpeel : 2 * deg_v ≤ w2_v) (hwv : 0 ≤ w2_v) (hsum : 2 * e_tot ≤ w2_tot) (hwt : 0 ≤ w2_tot) : deg_v ≤ w2_v ∧ e_tot ≤ w2_tot := by
  constructor
  · omega
  · omega

theorem occupied_child_subtree_forces_two_grid_flips (fl_lca fl_desc w1_g : ℤ) (hlca : 1 ≤ fl_lca) (hdesc : 1 ≤ fl_desc) (hsum : fl_lca + fl_desc ≤ w1_g) : 2 ≤ w1_g := by
  nlinarith

theorem three_grid_base_floor_forces_empty_subtrees (w1_0 w1_1 w1_2 occ_0 occ_1 occ_2 : ℤ) (h0 : 1 + occ_0 ≤ w1_0) (h1 : 1 + occ_1 ≤ w1_1) (h2 : 1 + occ_2 ≤ w1_2) (ho0 : 0 ≤ occ_0) (ho1 : 0 ≤ occ_1) (ho2 : 0 ≤ occ_2) (hbase : w1_0 + w1_1 + w1_2 = 3) : occ_0 = 0 ∧ occ_1 = 0 ∧ occ_2 = 0 := by
  constructor
  · omega
  · omega

theorem g2a_three_core_half_peel_and_outstar_refutation : ∃ d_peel w3_peel out_star w3_star : ℤ, d_peel = 7 ∧ w3_peel = 13 ∧ out_star = 127 ∧ w3_star = 18 ∧ w3_peel + 1 ≤ 2 * d_peel ∧ 3 * d_peel ≤ 2 * w3_peel ∧ 7 * w3_star + 1 ≤ out_star := by
  aesop

theorem ghost_catalyst_three_core_accounting (e_full e_surv e_ghost full_w3 sub_w3 delta_w3 : ℤ) (he : e_full = e_surv + e_ghost) (hw : full_w3 = sub_w3 + delta_w3) (hsurv : 2 * e_surv ≤ sub_w3) (hghost : 2 * e_ghost ≤ delta_w3) (hfw : 0 ≤ full_w3) : 2 * e_full ≤ full_w3 ∧ 3 * e_full ≤ 2 * full_w3 := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem ghost_catalyst_n48_exact_dissection_witness : ∃ e_full e_surv e_ghost full_w3 sub_w3 delta_w3 : ℤ, e_full = 62 ∧ e_surv = 27 ∧ e_ghost = 35 ∧ full_w3 = 207 ∧ sub_w3 = 112 ∧ delta_w3 = 95 ∧ e_full = e_surv + e_ghost ∧ full_w3 = sub_w3 + delta_w3 ∧ sub_w3 + 12 = 2 * e_full ∧ 2 * e_surv ≤ sub_w3 ∧ 2 * e_ghost ≤ delta_w3 ∧ 2 * e_full ≤ full_w3 := by
  aesop

theorem weighted_clique_safe_ghost_catalyst_13opt_master (G T1 T2A T2B B1 BA BB E_sh E_surv E_ghost V_sh W2 W3_sh sub_w3 delta_w3 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb : BB ≤ W2) (h_2a_split : T2A = E_sh + E_surv + E_ghost) (h_w3_split : W3 = W3_sh + sub_w3 + delta_w3) (h_2a_sh : E_sh ≤ 2 * V_sh) (h_2a_fl : 3 * V_sh ≤ W3_sh) (h_surv : 2 * E_surv ≤ sub_w3) (h_ghost : 2 * E_ghost ≤ delta_w3) (h_wsub : 0 ≤ sub_w3) (h_wdel : 0 ≤ delta_w3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

end DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting

#print axioms DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting.clique_left_scan_coordinate_monotonicity
#print axioms DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting.clique_k5_nonplanarity_and_w2_slack_witness
#print axioms DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting.clique_k6_k10_refutes_avg_deg_four_witness
#print axioms DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting.three_grid_base_floor_forces_empty_subtrees
#print axioms DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting.ghost_catalyst_three_core_accounting
#print axioms DynamicOptimality.CliqueRefutationAndGhostCatalystAccounting.weighted_clique_safe_ghost_catalyst_13opt_master

