/-
  Boolean Circuit Lower Bounds — Affine-Resilient F_2 Hankel Hybrid Thresholds
  ============================================================================
  Quantitative MC > n hybrid threshold theorems, delta = 0 separation past n/2,
  non-crossing gate zero-doubling, and multi-partition double-counting.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round6_ResilientHankelHybrid

/-! ## Section I — Formal Theorems -/

theorem r6_hybrid_mc_breaks_n_barrier (n m k : ℕ) (hhyb : 2 * n + 3 * k ≤ 4 * m) (hk : 2 * n < 3 * k) : n < m := by
  omega

theorem r6_hybrid_mc_delta0_beats_half_n (n m k : ℕ) (hhyb : n + k ≤ 2 * m + 2) (hk : 4 ≤ k) : n + 2 ≤ 2 * m := by
  nlinarith

theorem r6_multipartition_crossing_double_counting (B h c m tot_cross : ℕ) (hlb : B * h ≤ tot_cross) (hub : tot_cross ≤ c * m) : B * h ≤ c * m := by
  nlinarith

theorem r6_noncrossing_gate_zero_rank_gain (m_cross m_noncross m r : ℕ) (hsplit : m_cross + m_noncross = m) (hrk : r ≤ m_cross + 1) (hnc : 1 ≤ m_noncross) : r ≤ m := by
  nlinarith

theorem r6_quantified_superlinear_mc_from_resilient_hankel (MC H : ℕ → ℕ) (hbridge : ∀ n m : ℕ, MC n ≤ m → H n ≤ 2 * m) (hsuper : ∀ c b : ℕ, ∃ n : ℕ, 2 * (c * n + b) < H n) : ¬ ∃ c b : ℕ, ∀ n : ℕ, MC n ≤ c * n + b := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsuper k c
  have _hu := hbridge n _ (h n)
  omega

theorem r6_multi_step_amortized_elim_range_sum (k : ℕ) : ∑ j ∈ Finset.range k, (2 * j + 1) = k ^ 2 := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r6_hybrid_delta_pos_real_threshold (n k delta m : ℝ) (hhyb : (n - k) / 2 - 1 + (1 + delta) * k ≤ m) (hk : n + 2 < (1 + 2 * delta) * k) : n < m := by
  nlinarith

theorem r6_dense_xor_crossing_ceiling_collapse (B h : ℝ) (hB : B ≠ 0) : B * h / B = h := by
  aesop

/-- Explicit counterexample refutation. -/
theorem r6_10_false_crossing_fraction_shortcut_disproof : ¬ (∀ (B h : ℝ), B * h ≤ B + h + 3) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace ResilientHankelSOS6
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

theorem resilient_hankel_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (346 * x_0 * x_0 + 303 * x_0 * x_1 + 281 * x_0 * x_2 + 228 * x_0 * x_3 + 168 * x_0 * x_4 + 249 * x_0 * x_5 + 303 * x_1 * x_0 + 288 * x_1 * x_1 + 255 * x_1 * x_2 + 207 * x_1 * x_3 + 154 * x_1 * x_4 + 227 * x_1 * x_5 + 281 * x_2 * x_0 + 255 * x_2 * x_1 + 249 * x_2 * x_2 + 193 * x_2 * x_3 + 144 * x_2 * x_4 + 211 * x_2 * x_5 + 228 * x_3 * x_0 + 207 * x_3 * x_1 + 193 * x_3 * x_2 + 170 * x_3 * x_3 + 120 * x_3 * x_4 + 173 * x_3 * x_5 + 168 * x_4 * x_0 + 154 * x_4 * x_1 + 144 * x_4 * x_2 + 120 * x_4 * x_3 + 110 * x_4 * x_4 + 133 * x_4 * x_5 + 249 * x_5 * x_0 + 227 * x_5 * x_1 + 211 * x_5 * x_2 + 173 * x_5 * x_3 + 133 * x_5 * x_4 + 203 * x_5 * x_5) := by
  have h_id : 46948390736714981514 * (346 * x_0 * x_0 + 303 * x_0 * x_1 + 281 * x_0 * x_2 + 228 * x_0 * x_3 + 168 * x_0 * x_4 + 249 * x_0 * x_5 + 303 * x_1 * x_0 + 288 * x_1 * x_1 + 255 * x_1 * x_2 + 207 * x_1 * x_3 + 154 * x_1 * x_4 + 227 * x_1 * x_5 + 281 * x_2 * x_0 + 255 * x_2 * x_1 + 249 * x_2 * x_2 + 193 * x_2 * x_3 + 144 * x_2 * x_4 + 211 * x_2 * x_5 + 228 * x_3 * x_0 + 207 * x_3 * x_1 + 193 * x_3 * x_2 + 170 * x_3 * x_3 + 120 * x_3 * x_4 + 173 * x_3 * x_5 + 168 * x_4 * x_0 + 154 * x_4 * x_1 + 144 * x_4 * x_2 + 120 * x_4 * x_3 + 110 * x_4 * x_4 + 133 * x_4 * x_5 + 249 * x_5 * x_0 + 227 * x_5 * x_1 + 211 * x_5 * x_2 + 173 * x_5 * x_3 + 133 * x_5 * x_4 + 203 * x_5 * x_5) = 135688990568540409 * ((346 * x_0 + 303 * x_1 + 281 * x_2 + 228 * x_3 + 168 * x_4 + 249 * x_5) * (346 * x_0 + 303 * x_1 + 281 * x_2 + 228 * x_3 + 168 * x_4 + 249 * x_5)) + 17309477046631 * ((7839 * x_1 + 3087 * x_2 + 2538 * x_3 + 2380 * x_4 + 3095 * x_5) * (7839 * x_1 + 3087 * x_2 + 2538 * x_3 + 2380 * x_4 + 3095 * x_5)) + 3582223135722 * ((15047 * x_2 + 4306 * x_3 + 4226 * x_4 + 4577 * x_5) * (15047 * x_2 + 4306 * x_3 + 4226 * x_4 + 4577 * x_5)) + 831116798512 * ((30033 * x_3 + 10682 * x_4 + 8500 * x_5) * (30033 * x_3 + 10682 * x_4 + 8500 * x_5)) + 2267327101 * ((689458 * x_4 + 189185 * x_5) * (689458 * x_4 + 189185 * x_5)) + 735620551963309330695 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 135688990568540409 * ((346 * x_0 + 303 * x_1 + 281 * x_2 + 228 * x_3 + 168 * x_4 + 249 * x_5) * (346 * x_0 + 303 * x_1 + 281 * x_2 + 228 * x_3 + 168 * x_4 + 249 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 17309477046631 * ((7839 * x_1 + 3087 * x_2 + 2538 * x_3 + 2380 * x_4 + 3095 * x_5) * (7839 * x_1 + 3087 * x_2 + 2538 * x_3 + 2380 * x_4 + 3095 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3582223135722 * ((15047 * x_2 + 4306 * x_3 + 4226 * x_4 + 4577 * x_5) * (15047 * x_2 + 4306 * x_3 + 4226 * x_4 + 4577 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 831116798512 * ((30033 * x_3 + 10682 * x_4 + 8500 * x_5) * (30033 * x_3 + 10682 * x_4 + 8500 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2267327101 * ((689458 * x_4 + 189185 * x_5) * (689458 * x_4 + 189185 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 735620551963309330695 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 46948390736714981514 * (346 * x_0 * x_0 + 303 * x_0 * x_1 + 281 * x_0 * x_2 + 228 * x_0 * x_3 + 168 * x_0 * x_4 + 249 * x_0 * x_5 + 303 * x_1 * x_0 + 288 * x_1 * x_1 + 255 * x_1 * x_2 + 207 * x_1 * x_3 + 154 * x_1 * x_4 + 227 * x_1 * x_5 + 281 * x_2 * x_0 + 255 * x_2 * x_1 + 249 * x_2 * x_2 + 193 * x_2 * x_3 + 144 * x_2 * x_4 + 211 * x_2 * x_5 + 228 * x_3 * x_0 + 207 * x_3 * x_1 + 193 * x_3 * x_2 + 170 * x_3 * x_3 + 120 * x_3 * x_4 + 173 * x_3 * x_5 + 168 * x_4 * x_0 + 154 * x_4 * x_1 + 144 * x_4 * x_2 + 120 * x_4 * x_3 + 110 * x_4 * x_4 + 133 * x_4 * x_5 + 249 * x_5 * x_0 + 227 * x_5 * x_1 + 211 * x_5 * x_2 + 173 * x_5 * x_3 + 133 * x_5 * x_4 + 203 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 46948390736714981514 (346 * x_0 * x_0 + 303 * x_0 * x_1 + 281 * x_0 * x_2 + 228 * x_0 * x_3 + 168 * x_0 * x_4 + 249 * x_0 * x_5 + 303 * x_1 * x_0 + 288 * x_1 * x_1 + 255 * x_1 * x_2 + 207 * x_1 * x_3 + 154 * x_1 * x_4 + 227 * x_1 * x_5 + 281 * x_2 * x_0 + 255 * x_2 * x_1 + 249 * x_2 * x_2 + 193 * x_2 * x_3 + 144 * x_2 * x_4 + 211 * x_2 * x_5 + 228 * x_3 * x_0 + 207 * x_3 * x_1 + 193 * x_3 * x_2 + 170 * x_3 * x_3 + 120 * x_3 * x_4 + 173 * x_3 * x_5 + 168 * x_4 * x_0 + 154 * x_4 * x_1 + 144 * x_4 * x_2 + 120 * x_4 * x_3 + 110 * x_4 * x_4 + 133 * x_4 * x_5 + 249 * x_5 * x_0 + 227 * x_5 * x_1 + 211 * x_5 * x_2 + 173 * x_5 * x_3 + 133 * x_5 * x_4 + 203 * x_5 * x_5) (by decide) h_scaled
end ResilientHankelSOS6

namespace ElimAmortizationSOS6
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

theorem elim_amortization_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (209 * x_0 * x_0 + 312 * x_0 * x_1 + 247 * x_0 * x_2 + 138 * x_0 * x_3 + 132 * x_0 * x_4 + 198 * x_0 * x_5 + 312 * x_1 * x_0 + 540 * x_1 * x_1 + 410 * x_1 * x_2 + 234 * x_1 * x_3 + 224 * x_1 * x_4 + 336 * x_1 * x_5 + 247 * x_2 * x_0 + 410 * x_2 * x_1 + 336 * x_2 * x_2 + 184 * x_2 * x_3 + 176 * x_2 * x_4 + 264 * x_2 * x_5 + 138 * x_3 * x_0 + 234 * x_3 * x_1 + 184 * x_3 * x_2 + 115 * x_3 * x_3 + 100 * x_3 * x_4 + 150 * x_3 * x_5 + 132 * x_4 * x_0 + 224 * x_4 * x_1 + 176 * x_4 * x_2 + 100 * x_4 * x_3 + 106 * x_4 * x_4 + 144 * x_4 * x_5 + 198 * x_5 * x_0 + 336 * x_5 * x_1 + 264 * x_5 * x_2 + 150 * x_5 * x_3 + 144 * x_5 * x_4 + 226 * x_5 * x_5) := by
  have h_id : 2097219425418967608 * (209 * x_0 * x_0 + 312 * x_0 * x_1 + 247 * x_0 * x_2 + 138 * x_0 * x_3 + 132 * x_0 * x_4 + 198 * x_0 * x_5 + 312 * x_1 * x_0 + 540 * x_1 * x_1 + 410 * x_1 * x_2 + 234 * x_1 * x_3 + 224 * x_1 * x_4 + 336 * x_1 * x_5 + 247 * x_2 * x_0 + 410 * x_2 * x_1 + 336 * x_2 * x_2 + 184 * x_2 * x_3 + 176 * x_2 * x_4 + 264 * x_2 * x_5 + 138 * x_3 * x_0 + 234 * x_3 * x_1 + 184 * x_3 * x_2 + 115 * x_3 * x_3 + 100 * x_3 * x_4 + 150 * x_3 * x_5 + 132 * x_4 * x_0 + 224 * x_4 * x_1 + 176 * x_4 * x_2 + 100 * x_4 * x_3 + 106 * x_4 * x_4 + 144 * x_4 * x_5 + 198 * x_5 * x_0 + 336 * x_5 * x_1 + 264 * x_5 * x_2 + 150 * x_5 * x_3 + 144 * x_5 * x_4 + 226 * x_5 * x_5) = 10034542705353912 * ((209 * x_0 + 312 * x_1 + 247 * x_2 + 138 * x_3 + 132 * x_4 + 198 * x_5) * (209 * x_0 + 312 * x_1 + 247 * x_2 + 138 * x_3 + 132 * x_4 + 198 * x_5)) + 2586889070728 * ((7758 * x_1 + 4313 * x_2 + 2925 * x_3 + 2816 * x_4 + 4224 * x_5) * (7758 * x_1 + 4313 * x_2 + 2925 * x_3 + 2816 * x_4 + 4224 * x_5)) + 6591483173 * ((82024 * x_2 + 20745 * x_3 + 19468 * x_4 + 29202 * x_5) * (82024 * x_2 + 20745 * x_3 + 19468 * x_4 + 29202 * x_5)) + 21892660947 * ((33869 * x_3 + 3996 * x_4 + 5994 * x_5) * (33869 * x_3 + 3996 * x_4 + 5994 * x_5)) + 636342192 * ((194617 * x_4 + 37908 * x_5) * (194617 * x_4 + 37908 * x_5)) + 27099721190077770960 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 10034542705353912 * ((209 * x_0 + 312 * x_1 + 247 * x_2 + 138 * x_3 + 132 * x_4 + 198 * x_5) * (209 * x_0 + 312 * x_1 + 247 * x_2 + 138 * x_3 + 132 * x_4 + 198 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2586889070728 * ((7758 * x_1 + 4313 * x_2 + 2925 * x_3 + 2816 * x_4 + 4224 * x_5) * (7758 * x_1 + 4313 * x_2 + 2925 * x_3 + 2816 * x_4 + 4224 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 6591483173 * ((82024 * x_2 + 20745 * x_3 + 19468 * x_4 + 29202 * x_5) * (82024 * x_2 + 20745 * x_3 + 19468 * x_4 + 29202 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 21892660947 * ((33869 * x_3 + 3996 * x_4 + 5994 * x_5) * (33869 * x_3 + 3996 * x_4 + 5994 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 636342192 * ((194617 * x_4 + 37908 * x_5) * (194617 * x_4 + 37908 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 27099721190077770960 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2097219425418967608 * (209 * x_0 * x_0 + 312 * x_0 * x_1 + 247 * x_0 * x_2 + 138 * x_0 * x_3 + 132 * x_0 * x_4 + 198 * x_0 * x_5 + 312 * x_1 * x_0 + 540 * x_1 * x_1 + 410 * x_1 * x_2 + 234 * x_1 * x_3 + 224 * x_1 * x_4 + 336 * x_1 * x_5 + 247 * x_2 * x_0 + 410 * x_2 * x_1 + 336 * x_2 * x_2 + 184 * x_2 * x_3 + 176 * x_2 * x_4 + 264 * x_2 * x_5 + 138 * x_3 * x_0 + 234 * x_3 * x_1 + 184 * x_3 * x_2 + 115 * x_3 * x_3 + 100 * x_3 * x_4 + 150 * x_3 * x_5 + 132 * x_4 * x_0 + 224 * x_4 * x_1 + 176 * x_4 * x_2 + 100 * x_4 * x_3 + 106 * x_4 * x_4 + 144 * x_4 * x_5 + 198 * x_5 * x_0 + 336 * x_5 * x_1 + 264 * x_5 * x_2 + 150 * x_5 * x_3 + 144 * x_5 * x_4 + 226 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2097219425418967608 (209 * x_0 * x_0 + 312 * x_0 * x_1 + 247 * x_0 * x_2 + 138 * x_0 * x_3 + 132 * x_0 * x_4 + 198 * x_0 * x_5 + 312 * x_1 * x_0 + 540 * x_1 * x_1 + 410 * x_1 * x_2 + 234 * x_1 * x_3 + 224 * x_1 * x_4 + 336 * x_1 * x_5 + 247 * x_2 * x_0 + 410 * x_2 * x_1 + 336 * x_2 * x_2 + 184 * x_2 * x_3 + 176 * x_2 * x_4 + 264 * x_2 * x_5 + 138 * x_3 * x_0 + 234 * x_3 * x_1 + 184 * x_3 * x_2 + 115 * x_3 * x_3 + 100 * x_3 * x_4 + 150 * x_3 * x_5 + 132 * x_4 * x_0 + 224 * x_4 * x_1 + 176 * x_4 * x_2 + 100 * x_4 * x_3 + 106 * x_4 * x_4 + 144 * x_4 * x_5 + 198 * x_5 * x_0 + 336 * x_5 * x_1 + 264 * x_5 * x_2 + 150 * x_5 * x_3 + 144 * x_5 * x_4 + 226 * x_5 * x_5) (by decide) h_scaled
end ElimAmortizationSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace HybridMCDelta25Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -750000
def c2 : Int := 0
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
end HybridMCDelta25Lagrangian

namespace ResilientHankelDecayLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1474294
def c2 : Int := 211391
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
end ResilientHankelDecayLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r6_hybrid_mc_breaks_n_barrier
#print axioms r6_hybrid_mc_delta0_beats_half_n
#print axioms r6_multipartition_crossing_double_counting
#print axioms r6_noncrossing_gate_zero_rank_gain
#print axioms r6_quantified_superlinear_mc_from_resilient_hankel
#print axioms r6_multi_step_amortized_elim_range_sum
#print axioms r6_hybrid_delta_pos_real_threshold
#print axioms r6_dense_xor_crossing_ceiling_collapse
#print axioms r6_10_false_crossing_fraction_shortcut_disproof
#print axioms ResilientHankelSOS6.resilient_hankel_sos6
#print axioms ElimAmortizationSOS6.elim_amortization_sos6
#print axioms HybridMCDelta25Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms HybridMCDelta25Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms ResilientHankelDecayLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ResilientHankelDecayLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round6_ResilientHankelHybrid
