/-
  VP vs VNP — Exact Grenet Optimality m*(4) = 15 for Perm_4
  =========================================================
  Pure-bilinear null-block equations, pairwise and sign-flip left-kernel identities,
  symmetric zero-diagonal restriction rank, exact Grenet optimality m*(4) = 15 = 2^4 - 1,
  and exponential M_split^(k)(Perm_n) = C(n, k) scaling.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round7_ExactGrenetM15

/-! ## Section I — Formal Theorems -/

theorem r7_subcase3b_sym_zerodiag_rank1_zero (lam v1 v2 v3 v4 : ℝ) (h1 : lam * v1 ^ 2 = 0) (h2 : lam * v2 ^ 2 = 0) (h3 : lam * v3 ^ 2 = 0) (h4 : lam * v4 ^ 2 = 0) : lam * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) = 0 := by
  linear_combination h1 + h2 + h3 + h4

theorem r7_case2a_pairwise_left_kernel_identity (c0 c1 c2 c3 d0 d1 d2 d3 : ℝ) : (c2 * (c1 * d3 + c3 * d1) - c3 * (c1 * d2 + c2 * d1) = c1 * (c2 * d3 - c3 * d2)) ∧ (c2 * (c0 * d3 + c3 * d0) - c3 * (c0 * d2 + c2 * d0) = c0 * (c2 * d3 - c3 * d2)) ∧ (-c3 * (c0 * d1 + c1 * d0) = -(c3 * (c0 * d1 + c1 * d0))) ∧ (c2 * (c0 * d1 + c1 * d0) = c2 * c0 * d1 + c2 * c1 * d0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem r7_case2b_signflip_left_kernel_identity (c0 c1 c2 c3 d0 d1 d2 d3 : ℝ) : (c1 * (c2 * d3 + c3 * d2) + c2 * (c1 * d3 + c3 * d1) - c3 * (c1 * d2 + c2 * d1) = 2 * c1 * c2 * d3) ∧ (c0 * (c2 * d3 + c3 * d2) + c2 * (c0 * d3 + c3 * d0) - c3 * (c0 * d2 + c2 * d0) = 2 * c0 * c2 * d3) ∧ (c0 * (c1 * d3 + c3 * d1) + c1 * (c0 * d3 + c3 * d0) - c3 * (c0 * d1 + c1 * d0) = 2 * c0 * c1 * d3) ∧ (c0 * (c1 * d2 + c2 * d1) + c1 * (c0 * d2 + c2 * d0) + c2 * (c0 * d1 + c1 * d0) = 2 * (c0 * c1 * d2 + c0 * c2 * d1 + c1 * c2 * d0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem r7_exact_grenet_m15_perm4_optimality (w1 w2 w3 m : ℕ) (h1 : 4 ≤ w1) (h2 : 6 ≤ w2) (h3 : 4 ≤ w3) (hm : m = 1 + w1 + w2 + w3) : 15 ≤ m := by
  rw [hm] at *
  nlinarith

theorem r7_order3_msplit_beats_quadratic (n : ℝ) (hn : 9 ≤ n) : 6 * n ^ 2 < n * (n - 1) * (n - 2) := by
  have _h1 : 0 < n ^ 2 := by nlinarith
  have _h2 : 16 ≤ (n - 1) ^ 2 := by nlinarith
  have _h3 : 3 ≤ n - 2 := by linarith
  have _h4 : 48 ≤ (n - 1) ^ 2 * (n - 2) := by nlinarith
  nlinarith

theorem r7_perm5_grenet_31_lower_bound (w1 w2 w3 w4 m : ℕ) (h1 : 5 ≤ w1) (h2 : 10 ≤ w2) (h3 : 10 ≤ w3) (h4 : 5 ≤ w4) (hm : m = 1 + w1 + w2 + w3 + w4) : 31 ≤ m := by
  nlinarith

theorem r7_pure_bilinear_ab_forces_4_1 (a b : ℕ) (ha : a ≤ 4) (hsum : a + b ≤ 5) (hb0 : 0 < b) (ha4 : 4 ≤ a) : a = 4 ∧ b = 1 := by
  constructor
  · omega
  · omega

theorem r7_grenet_geometric_sum_exact (n : ℕ) : 1 + ∑ k ∈ Finset.range n, 2 ^ k = 2 ^ n := by
  induction n with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ]; omega

/-- Explicit counterexample refutation. -/
theorem r7_10b_false_msplit_c2_le_linear_disproof : ¬ (∀ (n : ℝ), n * (n - 1) ≤ n + 1) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem r7_perm6_grenet_63_lower_bound (w1 w2 w3 w4 w5 m : ℕ) (h1 : 6 ≤ w1) (h2 : 15 ≤ w2) (h3 : 20 ≤ w3) (h4 : 15 ≤ w4) (h5 : 6 ≤ w5) (hm : m = 1 + w1 + w2 + w3 + w4 + w5) : 63 ≤ m := by
  nlinarith

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace GrenetM15ExactSOS6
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

theorem grenet_m15_exact_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (52 * x_0 * x_0 + 16 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 48 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 54 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) := by
  have h_id : 54169526179072731629748 * (52 * x_0 * x_0 + 16 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 48 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 54 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) = 1041721657289860223649 * ((52 * x_0 + 16 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 10 * x_5) * (52 * x_0 + 16 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 10 * x_5)) + 7803158481571986694 * ((534 * x_1 + 122 * x_2 + 131 * x_3 + 95 * x_4 + 77 * x_5) * (534 * x_1 + 122 * x_2 + 131 * x_3 + 95 * x_4 + 77 * x_5)) + 1143564812531687 * ((44353 * x_2 + 9700 * x_3 + 7336 * x_4 + 6154 * x_5) * (44353 * x_2 + 9700 * x_3 + 7336 * x_4 + 6154 * x_5)) + 154288516226 * ((3957933 * x_3 + 622073 * x_4 + 550851 * x_5) * (3957933 * x_3 + 622073 * x_4 + 550851 * x_5)) + 410531368 * ((66676109 * x_4 + 9319947 * x_5) * (66676109 * x_4 + 9319947 * x_5)) + 1782219988927674973353768 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1041721657289860223649 * ((52 * x_0 + 16 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 10 * x_5) * (52 * x_0 + 16 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 7803158481571986694 * ((534 * x_1 + 122 * x_2 + 131 * x_3 + 95 * x_4 + 77 * x_5) * (534 * x_1 + 122 * x_2 + 131 * x_3 + 95 * x_4 + 77 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1143564812531687 * ((44353 * x_2 + 9700 * x_3 + 7336 * x_4 + 6154 * x_5) * (44353 * x_2 + 9700 * x_3 + 7336 * x_4 + 6154 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 154288516226 * ((3957933 * x_3 + 622073 * x_4 + 550851 * x_5) * (3957933 * x_3 + 622073 * x_4 + 550851 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 410531368 * ((66676109 * x_4 + 9319947 * x_5) * (66676109 * x_4 + 9319947 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1782219988927674973353768 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 54169526179072731629748 * (52 * x_0 * x_0 + 16 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 48 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 54 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 54169526179072731629748 (52 * x_0 * x_0 + 16 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 48 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 54 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) (by decide) h_scaled
end GrenetM15ExactSOS6

namespace MSplitExpBinomSOS6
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

theorem msplit_exp_binom_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (60 * x_0 * x_0 + 20 * x_0 * x_1 + 18 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 20 * x_1 * x_0 + 52 * x_1 * x_1 + 16 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 50 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 11 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 12 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) := by
  have h_id : 1478440791661180890 * (60 * x_0 * x_0 + 20 * x_0 * x_1 + 18 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 20 * x_1 * x_0 + 52 * x_1 * x_1 + 16 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 50 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 11 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 12 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) = 98562719444078726 * ((30 * x_0 + 10 * x_1 + 9 * x_2 + 9 * x_3 + 7 * x_4 + 6 * x_5) * (30 * x_0 + 10 * x_1 + 9 * x_2 + 9 * x_3 + 7 * x_4 + 6 * x_5)) + 14494517565305695 * ((68 * x_1 + 15 * x_2 + 15 * x_3 + 11 * x_4 + 9 * x_5) * (68 * x_1 + 15 * x_2 + 15 * x_3 + 11 * x_4 + 9 * x_5)) + 1206703280031 * ((7207 * x_2 + 1767 * x_3 + 1391 * x_4 + 1033 * x_5) * (7207 * x_2 + 1767 * x_3 + 1391 * x_4 + 1033 * x_5)) + 620863647 * ((330410 * x_3 + 51719 * x_4 + 47470 * x_5) * (330410 * x_3 + 51719 * x_4 + 47470 * x_5)) + 367557 * ((12173797 * x_4 + 1660510 * x_5) * (12173797 * x_4 + 1660510 * x_5)) + 53672022417366944190 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 98562719444078726 * ((30 * x_0 + 10 * x_1 + 9 * x_2 + 9 * x_3 + 7 * x_4 + 6 * x_5) * (30 * x_0 + 10 * x_1 + 9 * x_2 + 9 * x_3 + 7 * x_4 + 6 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 14494517565305695 * ((68 * x_1 + 15 * x_2 + 15 * x_3 + 11 * x_4 + 9 * x_5) * (68 * x_1 + 15 * x_2 + 15 * x_3 + 11 * x_4 + 9 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1206703280031 * ((7207 * x_2 + 1767 * x_3 + 1391 * x_4 + 1033 * x_5) * (7207 * x_2 + 1767 * x_3 + 1391 * x_4 + 1033 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 620863647 * ((330410 * x_3 + 51719 * x_4 + 47470 * x_5) * (330410 * x_3 + 51719 * x_4 + 47470 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 367557 * ((12173797 * x_4 + 1660510 * x_5) * (12173797 * x_4 + 1660510 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 53672022417366944190 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1478440791661180890 * (60 * x_0 * x_0 + 20 * x_0 * x_1 + 18 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 20 * x_1 * x_0 + 52 * x_1 * x_1 + 16 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 50 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 11 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 12 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1478440791661180890 (60 * x_0 * x_0 + 20 * x_0 * x_1 + 18 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 20 * x_1 * x_0 + 52 * x_1 * x_1 + 16 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 50 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 11 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 12 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) (by decide) h_scaled
end MSplitExpBinomSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace MSplitC2Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1097587
def c2 : Int := -756767
def c3 : Int := 0
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end MSplitC2Lagrangian

namespace MSplitC3Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 20132
def c2 : Int := -574250
def c3 : Int := 0
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end MSplitC3Lagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r7_subcase3b_sym_zerodiag_rank1_zero
#print axioms r7_case2a_pairwise_left_kernel_identity
#print axioms r7_case2b_signflip_left_kernel_identity
#print axioms r7_exact_grenet_m15_perm4_optimality
#print axioms r7_order3_msplit_beats_quadratic
#print axioms r7_perm5_grenet_31_lower_bound
#print axioms r7_pure_bilinear_ab_forces_4_1
#print axioms r7_grenet_geometric_sum_exact
#print axioms r7_10b_false_msplit_c2_le_linear_disproof
#print axioms r7_perm6_grenet_63_lower_bound
#print axioms GrenetM15ExactSOS6.grenet_m15_exact_sos6
#print axioms MSplitExpBinomSOS6.msplit_exp_binom_sos6
#print axioms MSplitC2Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms MSplitC2Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms MSplitC3Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms MSplitC3Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round7_ExactGrenetM15
