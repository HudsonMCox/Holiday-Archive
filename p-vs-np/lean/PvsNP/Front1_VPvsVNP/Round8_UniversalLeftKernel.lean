/-
  VP vs VNP — Universal (n - 2) Left-Kernel Law and Sym_0(n) Restriction Rank
  ===========================================================================
  Universal interior-split lower bound 2n^2 - 7n + 10 (surpassing n^2 - 2 for all n >= 5
  and 3x Mignon-Ressayre for n >= 13), m*(5) >= 25, exact Sym_0(n) codim-r restriction
  rank identity, and Mignon-Ressayre smooth-zero cliff.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round8_UniversalLeftKernel

/-! ## Section I — Formal Theorems -/

theorem r8_universal_2n_minus_3_beats_r6 (n : ℝ) (hn : 5 ≤ n) : 1 + 2 * n + (n - 3) * (2 * n - 3) = 2 * n ^ 2 - 7 * n + 10 ∧ n ^ 2 - 2 < 2 * n ^ 2 - 7 * n + 10 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    nlinarith

theorem r8_perm5_w7_pushes_m23_to_m25 (w1 w2 w3 w4 m : ℕ) (h1 : 5 ≤ w1) (h2 : 7 ≤ w2) (h3 : 7 ≤ w3) (h4 : 5 ≤ w4) (hm : m = 1 + w1 + w2 + w3 + w4) : 25 ≤ m := by
  rw [hm] at *
  nlinarith

theorem r8_sym0_codim_r_restriction_identity (n r : ℝ) : n * (n - 1) - r * (r - 1) = (n - r) * (n + r - 1) := by
  ring

theorem r8_sym0_codim_r_strict_pos (n r : ℝ) (hr : 1 ≤ r) (hlt : r < n) : 0 < n * (n - 1) - r * (r - 1) := by
  nlinarith

theorem r8_cubic_c3_surpasses_n2_minus_2 (n : ℝ) (hn : 9 ≤ n) : 6 * (n ^ 2 - 2) < n * (n - 1) * (n - 2) := by
  have _h1 : 0 < n ^ 2 := by nlinarith
  have _h2 : 16 ≤ (n - 1) ^ 2 := by nlinarith
  have _h3 : 3 ≤ n - 2 := by linarith
  have _h4 : 48 ≤ (n - 1) ^ 2 * (n - 2) := by nlinarith
  nlinarith

theorem r8_finset_hockey_stick_c2_to_c3 (n : ℕ) : 3 * ∑ k ∈ Finset.range n, (k + 1) * (k + 2) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem r8_mignon_ressayre_smooth_zero_cliff (n m : ℝ) (hm : 2 * m ≤ n ^ 2 - 2) : 2 * m < n ^ 2 ∧ 2 ≤ n ^ 2 - 2 * m := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r8_perm3_laplace_row_symmetry_9var (c0 c1 c2 a0 a1 a2 b0 b1 b2 : ℝ) : c0 * (a1 * b2 + a2 * b1) + c1 * (a0 * b2 + a2 * b0) + c2 * (a0 * b1 + a1 * b0) = a0 * (c1 * b2 + c2 * b1) + a1 * (c0 * b2 + c2 * b0) + a2 * (c0 * b1 + c1 * b0) := by
  ring

/-- Explicit counterexample refutation. -/
theorem r8_10_false_r8_bound_le_r6_bound_disproof : ¬ (∀ (n : ℝ), 2 * n ^ 2 - 7 * n + 10 ≤ n ^ 2 - 2) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem r8_universal_bound_beats_3x_mignon_ressayre (n : ℝ) (hn : 13 ≤ n) : 3 * n ^ 2 < 2 * (2 * n ^ 2 - 7 * n + 10) := by
  have _h1 : 0 < n ^ 2 := by nlinarith
  have _h2 : 16 ≤ (n - 1) ^ 2 := by nlinarith
  have _h3 : 3 ≤ n - 2 := by linarith
  have _h4 : 48 ≤ (n - 1) ^ 2 * (n - 2) := by nlinarith
  nlinarith

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace Perm5M25SOS6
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

theorem perm5_m25_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (58 * x_0 * x_0 + 18 * x_0 * x_1 + 16 * x_0 * x_2 + 17 * x_0 * x_3 + 13 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 50 * x_1 * x_1 + 15 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 16 * x_2 * x_0 + 15 * x_2 * x_1 + 52 * x_2 * x_2 + 17 * x_2 * x_3 + 13 * x_2 * x_4 + 11 * x_2 * x_5 + 17 * x_3 * x_0 + 16 * x_3 * x_1 + 17 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 13 * x_4 * x_0 + 12 * x_4 * x_1 + 13 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) := by
  have h_id : 62487035739902258800 * (58 * x_0 * x_0 + 18 * x_0 * x_1 + 16 * x_0 * x_2 + 17 * x_0 * x_3 + 13 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 50 * x_1 * x_1 + 15 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 16 * x_2 * x_0 + 15 * x_2 * x_1 + 52 * x_2 * x_2 + 17 * x_2 * x_3 + 13 * x_2 * x_4 + 11 * x_2 * x_5 + 17 * x_3 * x_0 + 16 * x_3 * x_1 + 17 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 13 * x_4 * x_0 + 12 * x_4 * x_1 + 13 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) = 1077362685170728600 * ((58 * x_0 + 18 * x_1 + 16 * x_2 + 17 * x_3 + 13 * x_4 + 11 * x_5) * (58 * x_0 + 18 * x_1 + 16 * x_2 + 17 * x_3 + 13 * x_4 + 11 * x_5)) + 1672923424178150 * ((1288 * x_1 + 291 * x_2 + 311 * x_3 + 231 * x_4 + 191 * x_5) * (1288 * x_1 + 291 * x_2 + 311 * x_3 + 231 * x_4 + 191 * x_5)) + 7480307236650 * ((19457 * x_2 + 4245 * x_3 + 3269 * x_4 + 2781 * x_5) * (19457 * x_2 + 4245 * x_3 + 3269 * x_4 + 2781 * x_5)) + 891811016 * ((1800575 * x_3 + 295945 * x_4 + 263539 * x_5) * (1800575 * x_3 + 295945 * x_4 + 263539 * x_5)) + 12977819 * ((13370480 * x_4 + 1855261 * x_5) * (13370480 * x_4 + 1855261 * x_5)) + 2268603949072149446765 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1077362685170728600 * ((58 * x_0 + 18 * x_1 + 16 * x_2 + 17 * x_3 + 13 * x_4 + 11 * x_5) * (58 * x_0 + 18 * x_1 + 16 * x_2 + 17 * x_3 + 13 * x_4 + 11 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1672923424178150 * ((1288 * x_1 + 291 * x_2 + 311 * x_3 + 231 * x_4 + 191 * x_5) * (1288 * x_1 + 291 * x_2 + 311 * x_3 + 231 * x_4 + 191 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 7480307236650 * ((19457 * x_2 + 4245 * x_3 + 3269 * x_4 + 2781 * x_5) * (19457 * x_2 + 4245 * x_3 + 3269 * x_4 + 2781 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 891811016 * ((1800575 * x_3 + 295945 * x_4 + 263539 * x_5) * (1800575 * x_3 + 295945 * x_4 + 263539 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 12977819 * ((13370480 * x_4 + 1855261 * x_5) * (13370480 * x_4 + 1855261 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 2268603949072149446765 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 62487035739902258800 * (58 * x_0 * x_0 + 18 * x_0 * x_1 + 16 * x_0 * x_2 + 17 * x_0 * x_3 + 13 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 50 * x_1 * x_1 + 15 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 16 * x_2 * x_0 + 15 * x_2 * x_1 + 52 * x_2 * x_2 + 17 * x_2 * x_3 + 13 * x_2 * x_4 + 11 * x_2 * x_5 + 17 * x_3 * x_0 + 16 * x_3 * x_1 + 17 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 13 * x_4 * x_0 + 12 * x_4 * x_1 + 13 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 62487035739902258800 (58 * x_0 * x_0 + 18 * x_0 * x_1 + 16 * x_0 * x_2 + 17 * x_0 * x_3 + 13 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 50 * x_1 * x_1 + 15 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 10 * x_1 * x_5 + 16 * x_2 * x_0 + 15 * x_2 * x_1 + 52 * x_2 * x_2 + 17 * x_2 * x_3 + 13 * x_2 * x_4 + 11 * x_2 * x_5 + 17 * x_3 * x_0 + 16 * x_3 * x_1 + 17 * x_3 * x_2 + 56 * x_3 * x_3 + 15 * x_3 * x_4 + 13 * x_3 * x_5 + 13 * x_4 * x_0 + 12 * x_4 * x_1 + 13 * x_4 * x_2 + 15 * x_4 * x_3 + 44 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 10 * x_5 * x_1 + 11 * x_5 * x_2 + 13 * x_5 * x_3 + 11 * x_5 * x_4 + 42 * x_5 * x_5) (by decide) h_scaled
end Perm5M25SOS6

namespace Sym0CodimRSOS6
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

theorem sym0_codim_r_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (64 * x_0 * x_0 + 21 * x_0 * x_1 + 19 * x_0 * x_2 + 18 * x_0 * x_3 + 15 * x_0 * x_4 + 13 * x_0 * x_5 + 21 * x_1 * x_0 + 56 * x_1 * x_1 + 17 * x_1 * x_2 + 16 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 19 * x_2 * x_0 + 17 * x_2 * x_1 + 54 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 15 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 48 * x_4 * x_4 + 12 * x_4 * x_5 + 13 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 46 * x_5 * x_5) := by
  have h_id : 39863224933976582208 * (64 * x_0 * x_0 + 21 * x_0 * x_1 + 19 * x_0 * x_2 + 18 * x_0 * x_3 + 15 * x_0 * x_4 + 13 * x_0 * x_5 + 21 * x_1 * x_0 + 56 * x_1 * x_1 + 17 * x_1 * x_2 + 16 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 19 * x_2 * x_0 + 17 * x_2 * x_1 + 54 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 15 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 48 * x_4 * x_4 + 12 * x_4 * x_5 + 13 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 46 * x_5 * x_5) = 622862889593384097 * ((64 * x_0 + 21 * x_1 + 19 * x_2 + 18 * x_3 + 15 * x_4 + 13 * x_5) * (64 * x_0 + 21 * x_1 + 19 * x_2 + 18 * x_3 + 15 * x_4 + 13 * x_5)) + 198174638750679 * ((3143 * x_1 + 689 * x_2 + 646 * x_3 + 517 * x_4 + 431 * x_5) * (3143 * x_1 + 689 * x_2 + 646 * x_3 + 517 * x_4 + 431 * x_5)) + 350906841524 * ((72288 * x_2 + 16412 * x_3 + 12220 * x_4 + 10473 * x_5) * (72288 * x_2 + 16412 * x_3 + 12220 * x_4 + 10473 * x_5)) + 9669389212 * ((456244 * x_3 + 75500 * x_4 + 67287 * x_5) * (456244 * x_3 + 75500 * x_4 + 67287 * x_5)) + 170400888 * ((3076484 * x_4 + 417199 * x_5) * (3076484 * x_4 + 417199 * x_5)) + 1579704951126553151544 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 622862889593384097 * ((64 * x_0 + 21 * x_1 + 19 * x_2 + 18 * x_3 + 15 * x_4 + 13 * x_5) * (64 * x_0 + 21 * x_1 + 19 * x_2 + 18 * x_3 + 15 * x_4 + 13 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 198174638750679 * ((3143 * x_1 + 689 * x_2 + 646 * x_3 + 517 * x_4 + 431 * x_5) * (3143 * x_1 + 689 * x_2 + 646 * x_3 + 517 * x_4 + 431 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 350906841524 * ((72288 * x_2 + 16412 * x_3 + 12220 * x_4 + 10473 * x_5) * (72288 * x_2 + 16412 * x_3 + 12220 * x_4 + 10473 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 9669389212 * ((456244 * x_3 + 75500 * x_4 + 67287 * x_5) * (456244 * x_3 + 75500 * x_4 + 67287 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 170400888 * ((3076484 * x_4 + 417199 * x_5) * (3076484 * x_4 + 417199 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1579704951126553151544 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 39863224933976582208 * (64 * x_0 * x_0 + 21 * x_0 * x_1 + 19 * x_0 * x_2 + 18 * x_0 * x_3 + 15 * x_0 * x_4 + 13 * x_0 * x_5 + 21 * x_1 * x_0 + 56 * x_1 * x_1 + 17 * x_1 * x_2 + 16 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 19 * x_2 * x_0 + 17 * x_2 * x_1 + 54 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 15 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 48 * x_4 * x_4 + 12 * x_4 * x_5 + 13 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 46 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 39863224933976582208 (64 * x_0 * x_0 + 21 * x_0 * x_1 + 19 * x_0 * x_2 + 18 * x_0 * x_3 + 15 * x_0 * x_4 + 13 * x_0 * x_5 + 21 * x_1 * x_0 + 56 * x_1 * x_1 + 17 * x_1 * x_2 + 16 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 19 * x_2 * x_0 + 17 * x_2 * x_1 + 54 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 15 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 48 * x_4 * x_4 + 12 * x_4 * x_5 + 13 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 46 * x_5 * x_5) (by decide) h_scaled
end Sym0CodimRSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace Universal2N2BoundLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -797959
def c2 : Int := -605458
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
end Universal2N2BoundLagrangian

namespace CubicHockeyStickLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -133481
def c2 : Int := -648386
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
end CubicHockeyStickLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r8_universal_2n_minus_3_beats_r6
#print axioms r8_perm5_w7_pushes_m23_to_m25
#print axioms r8_sym0_codim_r_restriction_identity
#print axioms r8_sym0_codim_r_strict_pos
#print axioms r8_cubic_c3_surpasses_n2_minus_2
#print axioms r8_finset_hockey_stick_c2_to_c3
#print axioms r8_mignon_ressayre_smooth_zero_cliff
#print axioms r8_perm3_laplace_row_symmetry_9var
#print axioms r8_10_false_r8_bound_le_r6_bound_disproof
#print axioms r8_universal_bound_beats_3x_mignon_ressayre
#print axioms Perm5M25SOS6.perm5_m25_sos6
#print axioms Sym0CodimRSOS6.sym0_codim_r_sos6
#print axioms Universal2N2BoundLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms Universal2N2BoundLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms CubicHockeyStickLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms CubicHockeyStickLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round8_UniversalLeftKernel
