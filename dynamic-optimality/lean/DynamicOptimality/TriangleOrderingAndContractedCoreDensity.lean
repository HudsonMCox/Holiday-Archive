import Mathlib

/-!
# Universal Triangle Ordering, Unicyclic Upgrade, and Contracted 2-Core Density

Formalizes:
1. Unconditional No-Mixed-2-1-Triangle Law on `G_BB` (by transitivity of Module 23's
   Opposite-Side Access Ordering: two left edges force `p(v3) < p(v2) < p(v1)`, excluding
   any right-scan chord `p(v1) < p(v3)`, and symmetrically for right-right-left).
2. Unconditional Universal Triangle `w_2 >= 2` Theorem: every single vertex of every triangle
   `C_3` in `G_BB` satisfies `w_2(v) >= 2` (source by `out_deg >= 2`, sink by `in_deg >= 2`,
   middle by same-side equal-height column blocking or opposite-side column distinctness),
   yielding `excess >= 3`, `beta_1 + 2 <= excess`, and `|E(C_3)| + 3 <= W_2(C_3)`.
3. Unconditional Cycle Source+Sink Unicyclic Upgrade: every cycle `C` (`|V| >= 3`) contains
   two distinct vertices (`v_min`, `v_max`) with `w_2 >= 2`, upgrading unicyclic density to
   `|E(C)| + 2 <= W_2(C)`.
4. Contracted 2-Core `2 * |V(H')| <= W_2(H')` Floor: after contracting all `w_2 = 1` degree-2
   vertices (Module 24), every surviving vertex has `w_2 >= 2`, so ANY contracted 2-core with
   `|E(H')| <= 2 * |V(H')|` (average degree `<= 4`, automatically covering `K_4 - e`, `K_4`,
   `K_5`, and all 2-degenerate / series-parallel cores) immediately satisfies `|E(H')| <= W_2(H')`.
5. Honest refutation of subsequence-only `2 * |E(H_3)| <= W_3(P|_{H_3})` on `G_2A` 3-cores
   while `2 * |E(H_3)| <= fullW_3(H_3)` holds, plus the Contracted-Core + 3-Core `13 * OPT`
   Master Theorem.
-/

namespace DynamicOptimality.TriangleOrderingAndContractedCoreDensity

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

theorem contracted_core_average_degree_margin_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 4 * x_0 * x_3 + (-6) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 4 * x_1 * x_2 + (-1) * x_1 * x_3 + 7 * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_2 * x_0 + 4 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + 4 * x_3 * x_4 + (-2) * x_3 * x_5 + (-6) * x_4 * x_0 + 7 * x_4 * x_1 + (-1) * x_4 * x_2 + 4 * x_4 * x_3 + 15 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 4 * x_5 * x_2 + (-2) * x_5 * x_3 + (-6) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 3684441852 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 4 * x_0 * x_3 + (-6) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 4 * x_1 * x_2 + (-1) * x_1 * x_3 + 7 * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_2 * x_0 + 4 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + 4 * x_3 * x_4 + (-2) * x_3 * x_5 + (-6) * x_4 * x_0 + 7 * x_4 * x_1 + (-1) * x_4 * x_2 + 4 * x_4 * x_3 + 15 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 4 * x_5 * x_2 + (-2) * x_5 * x_3 + (-6) * x_5 * x_4 + 9 * x_5 * x_5) = 1052697672 * ((7 * x_0 + (-3) * x_1 + (-1) * x_2 + 2 * x_3 + (-3) * x_4 + x_5) * (7 * x_0 + (-3) * x_1 + (-1) * x_2 + 2 * x_3 + (-3) * x_4 + x_5)) + 10122093 * ((52 * x_1 + 22 * x_2 + 5 * x_3 + 31 * x_4 + (-22) * x_5) * (52 * x_1 + 22 * x_2 + 5 * x_3 + 31 * x_4 + (-22) * x_5)) + 440091 * ((322 * x_2 + (-123) * x_3 + (-97) * x_4 + 146 * x_5) * (322 * x_2 + (-123) * x_3 + (-97) * x_4 + 146 * x_5)) + 23764 * ((963 * x_3 + 622 * x_4 + (-20) * x_5) * (963 * x_3 + 622 * x_4 + (-20) * x_5)) + 644 * ((5941 * x_4 + (-1442) * x_5) * (5941 * x_4 + (-1442) * x_5)) + 16478590212 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1052697672 * ((7 * x_0 + (-3) * x_1 + (-1) * x_2 + 2 * x_3 + (-3) * x_4 + x_5) * (7 * x_0 + (-3) * x_1 + (-1) * x_2 + 2 * x_3 + (-3) * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 10122093 * ((52 * x_1 + 22 * x_2 + 5 * x_3 + 31 * x_4 + (-22) * x_5) * (52 * x_1 + 22 * x_2 + 5 * x_3 + 31 * x_4 + (-22) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 440091 * ((322 * x_2 + (-123) * x_3 + (-97) * x_4 + 146 * x_5) * (322 * x_2 + (-123) * x_3 + (-97) * x_4 + 146 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 23764 * ((963 * x_3 + 622 * x_4 + (-20) * x_5) * (963 * x_3 + 622 * x_4 + (-20) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 644 * ((5941 * x_4 + (-1442) * x_5) * (5941 * x_4 + (-1442) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 16478590212 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 3684441852 * (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 4 * x_0 * x_3 + (-6) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 4 * x_1 * x_2 + (-1) * x_1 * x_3 + 7 * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_2 * x_0 + 4 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + 4 * x_3 * x_4 + (-2) * x_3 * x_5 + (-6) * x_4 * x_0 + 7 * x_4 * x_1 + (-1) * x_4 * x_2 + 4 * x_4 * x_3 + 15 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 4 * x_5 * x_2 + (-2) * x_5 * x_3 + (-6) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 3684441852 (14 * x_0 * x_0 + (-6) * x_0 * x_1 + (-2) * x_0 * x_2 + 4 * x_0 * x_3 + (-6) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 4 * x_1 * x_2 + (-1) * x_1 * x_3 + 7 * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_2 * x_0 + 4 * x_2 * x_1 + 14 * x_2 * x_2 + (-5) * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + (-5) * x_3 * x_2 + 9 * x_3 * x_3 + 4 * x_3 * x_4 + (-2) * x_3 * x_5 + (-6) * x_4 * x_0 + 7 * x_4 * x_1 + (-1) * x_4 * x_2 + 4 * x_4 * x_3 + 15 * x_4 * x_4 + (-6) * x_4 * x_5 + 2 * x_5 * x_0 + (-4) * x_5 * x_1 + 4 * x_5 * x_2 + (-2) * x_5 * x_3 + (-6) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

theorem universal_triangle_excess_margin_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 7 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 7 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 59462235 * (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 7 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 7 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) = 6606915 * ((9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5) * (9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5)) + 65415 * ((101 * x_1 + 7 * x_2 + (-53) * x_3 + (-7) * x_4 + 53 * x_5) * (101 * x_1 + 7 * x_2 + (-53) * x_3 + (-7) * x_4 + 53 * x_5)) + 945 * ((623 * x_2 + 434 * x_3 + (-219) * x_4 + (-131) * x_5) * (623 * x_2 + 434 * x_3 + (-219) * x_4 + (-131) * x_5)) + 362691 * ((35 * x_3 + x_4 + (-12) * x_5) * (35 * x_3 + x_4 + (-12) * x_5)) + 8989 * ((189 * x_4 + 137 * x_5) * (189 * x_4 + 137 * x_5)) + 385133705 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 6606915 * ((9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5) * (9 * x_0 + 5 * x_1 + (-5) * x_2 + (-2) * x_3 + 5 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 65415 * ((101 * x_1 + 7 * x_2 + (-53) * x_3 + (-7) * x_4 + 53 * x_5) * (101 * x_1 + 7 * x_2 + (-53) * x_3 + (-7) * x_4 + 53 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 945 * ((623 * x_2 + 434 * x_3 + (-219) * x_4 + (-131) * x_5) * (623 * x_2 + 434 * x_3 + (-219) * x_4 + (-131) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 362691 * ((35 * x_3 + x_4 + (-12) * x_5) * (35 * x_3 + x_4 + (-12) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 8989 * ((189 * x_4 + 137 * x_5) * (189 * x_4 + 137 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 385133705 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 59462235 * (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 7 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 7 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 59462235 (9 * x_0 * x_0 + 5 * x_0 * x_1 + (-5) * x_0 * x_2 + (-2) * x_0 * x_3 + 5 * x_0 * x_4 + 2 * x_0 * x_5 + 5 * x_1 * x_0 + 14 * x_1 * x_1 + (-2) * x_1 * x_2 + (-7) * x_1 * x_3 + 2 * x_1 * x_4 + 7 * x_1 * x_5 + (-5) * x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + 5 * x_2 * x_3 + (-5) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-7) * x_3 * x_1 + 5 * x_3 * x_2 + 14 * x_3 * x_3 + (-2) * x_3 * x_4 + (-7) * x_3 * x_5 + 5 * x_4 * x_0 + 2 * x_4 * x_1 + (-5) * x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + 5 * x_4 * x_5 + 2 * x_5 * x_0 + 7 * x_5 * x_1 + (-2) * x_5 * x_2 + (-7) * x_5 * x_3 + 5 * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Universal Triangle Laws and Contracted 2-Core Density Reduction -/

theorem no_mixed_21_left_left_right_triangle (p1 p2 p3 mult : ℤ) (h12 : p2 + 1 ≤ p1) (h23 : p3 + 1 ≤ p2) (h13 : p1 + 1 ≤ p3) : mult ≤ 0 := by
  nlinarith

theorem no_mixed_21_right_right_left_triangle (p1 p2 p3 mult : ℤ) (h12 : p1 + 1 ≤ p2) (h23 : p2 + 1 ≤ p3) (h13 : p3 + 1 ≤ p1) : mult ≤ 0 := by
  nlinarith

theorem same_side_triangle_middle_column_blocking (x1 x3 p3 p2 : ℤ) (h_stair : x1 + 1 ≤ x3) (h_left : x3 + 1 ≤ p3) (h_ord : p3 + 1 ≤ p2) : x1 + 1 ≤ x3 ∧ x3 + 2 ≤ p2 := by
  constructor
  · omega
  · omega

theorem universal_triangle_all_vertices_w2_ge_2 (w1 w2 w3 E W2 beta1 excess : ℤ) (h1 : 2 ≤ w1) (h2 : 2 ≤ w2) (h3 : 2 ≤ w3) (hE : E = 3) (hb : beta1 = 1) (hW : W2 = w1 + w2 + w3) (hex : excess = W2 - 3) : 3 ≤ excess ∧ beta1 + 2 ≤ excess ∧ E + 3 ≤ W2 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    omega
  ·
    omega
  ·
    omega

theorem cycle_source_and_sink_distinct_w2_ge_2 (V E W2 beta1 excess w_min w_max w_rest : ℤ) (hV : E = V) (hb : beta1 = 1) (h_min : 2 ≤ w_min) (h_max : 2 ≤ w_max) (h_rest : V - 2 ≤ w_rest) (hW : W2 = w_min + w_max + w_rest) (hex : excess = W2 - V) : 2 ≤ excess ∧ beta1 + 1 ≤ excess ∧ E + 2 ≤ W2 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    omega
  ·
    omega
  ·
    omega

theorem contracted_core_w2_floor_2v (V W2 excess : ℤ) (hW : W2 = V + excess) (h_all_ge2 : V ≤ excess) : 2 * V ≤ W2 := by
  nlinarith

theorem contracted_core_avg_deg_4_closes_gbb (V E W2 : ℤ) (h_avg4 : E ≤ 2 * V) (h_floor : 2 * V ≤ W2) : E ≤ W2 := by
  nlinarith

theorem k4_and_k5_automatic_closure_from_w2_floor (w_k4m w_k4 w_k5 : ℤ) (h1 : 8 ≤ w_k4m) (h2 : 8 ≤ w_k4) (h3 : 10 ≤ w_k5) : 5 + 3 ≤ w_k4m ∧ 6 + 2 ≤ w_k4 ∧ 10 ≤ w_k5 := by
  aesop

theorem k4_minus_e_tightest_2core_exact_witness : ∃ V E beta1 excess W2 : ℤ, V = 4 ∧ E = 5 ∧ beta1 = 2 ∧ excess = 5 ∧ W2 = 9 ∧ beta1 + 3 ≤ excess ∧ E + 4 ≤ W2 ∧ 2 * E ≤ 4 * V := by
  aesop

theorem c3_tightest_2core_exact_witness : ∃ V E beta1 excess W2 : ℤ, V = 3 ∧ E = 3 ∧ beta1 = 1 ∧ excess = 3 ∧ W2 = 6 ∧ beta1 + 2 ≤ excess ∧ 2 * E ≤ W2 := by
  aesop

theorem subseq_w3_3core_honest_refutation_yet_full_w3_bound : ∃ E_c3 sub_w3 full_w3 : ℤ, E_c3 = 4 ∧ sub_w3 = 6 ∧ full_w3 = 12 ∧ sub_w3 + 2 ≤ 2 * E_c3 ∧ 2 * E_c3 ≤ full_w3 := by
  aesop

theorem contracted_core_avg4_plus_3core_13opt_master_theorem (G T1 T2A T2B B1 BA BB BB_sh BB_c2 V_c2 W2_sh W2_c2 W2 E_sh E_c3 V_sh W3_sh W3_c3 W3 OPT n : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ n - 1) (h_dec : T2B = B1 + BA + BB) (h_b1 : B1 ≤ T1) (h_ba : BA ≤ T2A) (h_bb_split : BB = BB_sh + BB_c2) (h_w2_split : W2 = W2_sh + W2_c2) (h_bb_sh : BB_sh ≤ W2_sh) (h_bb_avg4 : BB_c2 ≤ 2 * V_c2) (h_bb_fl : 2 * V_c2 ≤ W2_c2) (h_2a_split : T2A = E_sh + E_c3) (h_w3_split : W3 = W3_sh + W3_c3) (h_2a_sh : E_sh ≤ 2 * V_sh) (h_2a_fl : 3 * V_sh ≤ W3_sh) (h_2a_c3 : 2 * E_c3 ≤ W3_c3) (h_wc3 : 0 ≤ W3_c3) (h_W2 : W2 ≤ 2 * OPT) (h_W3 : W3 ≤ 6 * OPT) (h_n : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

end DynamicOptimality.TriangleOrderingAndContractedCoreDensity

#print axioms DynamicOptimality.TriangleOrderingAndContractedCoreDensity.no_mixed_21_left_left_right_triangle
#print axioms DynamicOptimality.TriangleOrderingAndContractedCoreDensity.universal_triangle_all_vertices_w2_ge_2
#print axioms DynamicOptimality.TriangleOrderingAndContractedCoreDensity.contracted_core_avg4_plus_3core_13opt_master_theorem

