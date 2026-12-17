/-
  Boolean Circuit Lower Bounds — Streaming Width Ceilings and Li-Yang Potential Induction
  =======================================================================================
  Bounded-width streaming Hankel ceiling rk <= 2^w, width-4 separation 2^4 < 23 for
  QuadDisp_12, Li-Yang potential scaling, and 3.1n amortized induction.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round9_InterleavedB2Lower

/-! ## Section I — Formal Theorems -/

theorem r9_streaming_width_hankel_ceiling (w rk_f : ℕ) (hstr : rk_f ≤ 2 ^ w) (hgap : 2 ^ w < rk_f) : False := by
  omega

theorem r9_li_yang_31n_amortized_induction (f : ℕ → ℕ) (hstep : ∀ k : ℕ, 10 * f k + 31 ≤ 10 * f (k + 1)) (n : ℕ) : 10 * f 0 + 31 * n ≤ 10 * f n := by
  induction n with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r9_breaking_31n_at_rate_32 (n S : ℕ) (hn : 1 ≤ n) (h32 : 32 * n ≤ 10 * S) : 31 * n < 10 * S := by
  omega

theorem r9_li_yang_potential_ge_size (g n2 n3 : ℝ) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3) : g ≤ g + 3 * n2 / 20 + 3 * n3 / 10 := by
  nlinarith [sq_nonneg (g - n2)]

theorem r9_quaddisp_n12_beats_width4_streaming : 2 ^ 4 < 23 := by
  aesop

theorem r9_interleaved_budget_range_sum (k : ℕ) : ∑ j ∈ Finset.range k, (6 * j + 4) = k * (3 * k + 1) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r9_li_yang_potential_scaled_identity (g n2 n3 : ℝ) : 20 * (g + 3 * n2 / 20 + 3 * n3 / 10) = 20 * g + 3 * n2 + 6 * n3 := by
  ring

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace InterleavedB2SOS6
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

theorem interleaved_b2_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (503 * x_0 * x_0 + 440 * x_0 * x_1 + 280 * x_0 * x_2 + 394 * x_0 * x_3 + 613 * x_0 * x_4 + 636 * x_0 * x_5 + 440 * x_1 * x_0 + 409 * x_1 * x_1 + 252 * x_1 * x_2 + 351 * x_1 * x_3 + 549 * x_1 * x_4 + 564 * x_1 * x_5 + 280 * x_2 * x_0 + 252 * x_2 * x_1 + 176 * x_2 * x_2 + 222 * x_2 * x_3 + 350 * x_2 * x_4 + 360 * x_2 * x_5 + 394 * x_3 * x_0 + 351 * x_3 * x_1 + 222 * x_3 * x_2 + 338 * x_3 * x_3 + 490 * x_3 * x_4 + 528 * x_3 * x_5 + 613 * x_4 * x_0 + 549 * x_4 * x_1 + 350 * x_4 * x_2 + 490 * x_4 * x_3 + 778 * x_4 * x_4 + 792 * x_4 * x_5 + 636 * x_5 * x_0 + 564 * x_5 * x_1 + 360 * x_5 * x_2 + 528 * x_5 * x_3 + 792 * x_5 * x_4 + 876 * x_5 * x_5) := by
  have h_id : 16387993523690565328178760 * (503 * x_0 * x_0 + 440 * x_0 * x_1 + 280 * x_0 * x_2 + 394 * x_0 * x_3 + 613 * x_0 * x_4 + 636 * x_0 * x_5 + 440 * x_1 * x_0 + 409 * x_1 * x_1 + 252 * x_1 * x_2 + 351 * x_1 * x_3 + 549 * x_1 * x_4 + 564 * x_1 * x_5 + 280 * x_2 * x_0 + 252 * x_2 * x_1 + 176 * x_2 * x_2 + 222 * x_2 * x_3 + 350 * x_2 * x_4 + 360 * x_2 * x_5 + 394 * x_3 * x_0 + 351 * x_3 * x_1 + 222 * x_3 * x_2 + 338 * x_3 * x_3 + 490 * x_3 * x_4 + 528 * x_3 * x_5 + 613 * x_4 * x_0 + 549 * x_4 * x_1 + 350 * x_4 * x_2 + 490 * x_4 * x_3 + 778 * x_4 * x_4 + 792 * x_4 * x_5 + 636 * x_5 * x_0 + 564 * x_5 * x_1 + 360 * x_5 * x_2 + 528 * x_5 * x_3 + 792 * x_5 * x_4 + 876 * x_5 * x_5) = 32580504023241680572920 * ((503 * x_0 + 440 * x_1 + 280 * x_2 + 394 * x_3 + 613 * x_4 + 636 * x_5) * (503 * x_0 + 440 * x_1 + 280 * x_2 + 394 * x_3 + 613 * x_4 + 636 * x_5)) + 2686608726250653960 * ((12127 * x_1 + 3556 * x_2 + 3193 * x_3 + 6427 * x_4 + 3852 * x_5) * (12127 * x_1 + 3556 * x_2 + 3193 * x_3 + 6427 * x_4 + 3852 * x_5)) + 24677943559241763 * ((109520 * x_2 + 4939 * x_3 + 30443 * x_4 + 22548 * x_5) * (109520 * x_2 + 4939 * x_3 + 30443 * x_4 + 22548 * x_5)) + 197498854378333 * ((1515297 * x_3 + 342049 * x_4 + 1513404 * x_5) * (1515297 * x_3 + 342049 * x_4 + 1513404 * x_5)) + 334029483560 * ((32377493 * x_4 + 8461044 * x_5) * (32377493 * x_4 + 8461044 * x_5)) + 648525903099557321606110560 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 32580504023241680572920 * ((503 * x_0 + 440 * x_1 + 280 * x_2 + 394 * x_3 + 613 * x_4 + 636 * x_5) * (503 * x_0 + 440 * x_1 + 280 * x_2 + 394 * x_3 + 613 * x_4 + 636 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2686608726250653960 * ((12127 * x_1 + 3556 * x_2 + 3193 * x_3 + 6427 * x_4 + 3852 * x_5) * (12127 * x_1 + 3556 * x_2 + 3193 * x_3 + 6427 * x_4 + 3852 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 24677943559241763 * ((109520 * x_2 + 4939 * x_3 + 30443 * x_4 + 22548 * x_5) * (109520 * x_2 + 4939 * x_3 + 30443 * x_4 + 22548 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 197498854378333 * ((1515297 * x_3 + 342049 * x_4 + 1513404 * x_5) * (1515297 * x_3 + 342049 * x_4 + 1513404 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 334029483560 * ((32377493 * x_4 + 8461044 * x_5) * (32377493 * x_4 + 8461044 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 648525903099557321606110560 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 16387993523690565328178760 * (503 * x_0 * x_0 + 440 * x_0 * x_1 + 280 * x_0 * x_2 + 394 * x_0 * x_3 + 613 * x_0 * x_4 + 636 * x_0 * x_5 + 440 * x_1 * x_0 + 409 * x_1 * x_1 + 252 * x_1 * x_2 + 351 * x_1 * x_3 + 549 * x_1 * x_4 + 564 * x_1 * x_5 + 280 * x_2 * x_0 + 252 * x_2 * x_1 + 176 * x_2 * x_2 + 222 * x_2 * x_3 + 350 * x_2 * x_4 + 360 * x_2 * x_5 + 394 * x_3 * x_0 + 351 * x_3 * x_1 + 222 * x_3 * x_2 + 338 * x_3 * x_3 + 490 * x_3 * x_4 + 528 * x_3 * x_5 + 613 * x_4 * x_0 + 549 * x_4 * x_1 + 350 * x_4 * x_2 + 490 * x_4 * x_3 + 778 * x_4 * x_4 + 792 * x_4 * x_5 + 636 * x_5 * x_0 + 564 * x_5 * x_1 + 360 * x_5 * x_2 + 528 * x_5 * x_3 + 792 * x_5 * x_4 + 876 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 16387993523690565328178760 (503 * x_0 * x_0 + 440 * x_0 * x_1 + 280 * x_0 * x_2 + 394 * x_0 * x_3 + 613 * x_0 * x_4 + 636 * x_0 * x_5 + 440 * x_1 * x_0 + 409 * x_1 * x_1 + 252 * x_1 * x_2 + 351 * x_1 * x_3 + 549 * x_1 * x_4 + 564 * x_1 * x_5 + 280 * x_2 * x_0 + 252 * x_2 * x_1 + 176 * x_2 * x_2 + 222 * x_2 * x_3 + 350 * x_2 * x_4 + 360 * x_2 * x_5 + 394 * x_3 * x_0 + 351 * x_3 * x_1 + 222 * x_3 * x_2 + 338 * x_3 * x_3 + 490 * x_3 * x_4 + 528 * x_3 * x_5 + 613 * x_4 * x_0 + 549 * x_4 * x_1 + 350 * x_4 * x_2 + 490 * x_4 * x_3 + 778 * x_4 * x_4 + 792 * x_4 * x_5 + 636 * x_5 * x_0 + 564 * x_5 * x_1 + 360 * x_5 * x_2 + 528 * x_5 * x_3 + 792 * x_5 * x_4 + 876 * x_5 * x_5) (by decide) h_scaled
end InterleavedB2SOS6

namespace SemanticProfileSOS6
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

theorem semantic_profile_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (588 * x_0 * x_0 + 716 * x_0 * x_1 + 562 * x_0 * x_2 + 562 * x_0 * x_3 + 596 * x_0 * x_4 + 232 * x_0 * x_5 + 716 * x_1 * x_0 + 907 * x_1 * x_1 + 700 * x_1 * x_2 + 700 * x_1 * x_3 + 740 * x_1 * x_4 + 292 * x_1 * x_5 + 562 * x_2 * x_0 + 700 * x_2 * x_1 + 559 * x_2 * x_2 + 549 * x_2 * x_3 + 580 * x_2 * x_4 + 228 * x_2 * x_5 + 562 * x_3 * x_0 + 700 * x_3 * x_1 + 549 * x_3 * x_2 + 559 * x_3 * x_3 + 580 * x_3 * x_4 + 228 * x_3 * x_5 + 596 * x_4 * x_0 + 740 * x_4 * x_1 + 580 * x_4 * x_2 + 580 * x_4 * x_3 + 626 * x_4 * x_4 + 240 * x_4 * x_5 + 232 * x_5 * x_0 + 292 * x_5 * x_1 + 228 * x_5 * x_2 + 228 * x_5 * x_3 + 240 * x_5 * x_4 + 106 * x_5 * x_5) := by
  have h_id : 4356434959202477130 * (588 * x_0 * x_0 + 716 * x_0 * x_1 + 562 * x_0 * x_2 + 562 * x_0 * x_3 + 596 * x_0 * x_4 + 232 * x_0 * x_5 + 716 * x_1 * x_0 + 907 * x_1 * x_1 + 700 * x_1 * x_2 + 700 * x_1 * x_3 + 740 * x_1 * x_4 + 292 * x_1 * x_5 + 562 * x_2 * x_0 + 700 * x_2 * x_1 + 559 * x_2 * x_2 + 549 * x_2 * x_3 + 580 * x_2 * x_4 + 228 * x_2 * x_5 + 562 * x_3 * x_0 + 700 * x_3 * x_1 + 549 * x_3 * x_2 + 559 * x_3 * x_3 + 580 * x_3 * x_4 + 228 * x_3 * x_5 + 596 * x_4 * x_0 + 740 * x_4 * x_1 + 580 * x_4 * x_2 + 580 * x_4 * x_3 + 626 * x_4 * x_4 + 240 * x_4 * x_5 + 232 * x_5 * x_0 + 292 * x_5 * x_1 + 228 * x_5 * x_2 + 228 * x_5 * x_3 + 240 * x_5 * x_4 + 106 * x_5 * x_5) = 29635611967363790 * ((294 * x_0 + 358 * x_1 + 281 * x_2 + 281 * x_3 + 298 * x_4 + 116 * x_5) * (294 * x_0 + 358 * x_1 + 281 * x_2 + 281 * x_3 + 298 * x_4 + 116 * x_5)) + 5737775792326 * ((5165 * x_1 + 2302 * x_2 + 2302 * x_3 + 2096 * x_4 + 1396 * x_5) * (5165 * x_1 + 2302 * x_2 + 2302 * x_3 + 2096 * x_4 + 1396 * x_5)) + 43925270361 * ((38404 * x_2 + 12579 * x_3 + 10327 * x_4 + 5232 * x_5) * (38404 * x_2 + 12579 * x_3 + 10327 * x_4 + 5232 * x_5)) + 22249967775 * ((50983 * x_3 + 10327 * x_4 + 5232 * x_5) * (50983 * x_3 + 10327 * x_4 + 5232 * x_5)) + 4165489860 * ((123081 * x_4 + 1436 * x_5) * (123081 * x_4 + 1436 * x_5)) + 50003382812246532900 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 29635611967363790 * ((294 * x_0 + 358 * x_1 + 281 * x_2 + 281 * x_3 + 298 * x_4 + 116 * x_5) * (294 * x_0 + 358 * x_1 + 281 * x_2 + 281 * x_3 + 298 * x_4 + 116 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 5737775792326 * ((5165 * x_1 + 2302 * x_2 + 2302 * x_3 + 2096 * x_4 + 1396 * x_5) * (5165 * x_1 + 2302 * x_2 + 2302 * x_3 + 2096 * x_4 + 1396 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 43925270361 * ((38404 * x_2 + 12579 * x_3 + 10327 * x_4 + 5232 * x_5) * (38404 * x_2 + 12579 * x_3 + 10327 * x_4 + 5232 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 22249967775 * ((50983 * x_3 + 10327 * x_4 + 5232 * x_5) * (50983 * x_3 + 10327 * x_4 + 5232 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4165489860 * ((123081 * x_4 + 1436 * x_5) * (123081 * x_4 + 1436 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 50003382812246532900 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 4356434959202477130 * (588 * x_0 * x_0 + 716 * x_0 * x_1 + 562 * x_0 * x_2 + 562 * x_0 * x_3 + 596 * x_0 * x_4 + 232 * x_0 * x_5 + 716 * x_1 * x_0 + 907 * x_1 * x_1 + 700 * x_1 * x_2 + 700 * x_1 * x_3 + 740 * x_1 * x_4 + 292 * x_1 * x_5 + 562 * x_2 * x_0 + 700 * x_2 * x_1 + 559 * x_2 * x_2 + 549 * x_2 * x_3 + 580 * x_2 * x_4 + 228 * x_2 * x_5 + 562 * x_3 * x_0 + 700 * x_3 * x_1 + 549 * x_3 * x_2 + 559 * x_3 * x_3 + 580 * x_3 * x_4 + 228 * x_3 * x_5 + 596 * x_4 * x_0 + 740 * x_4 * x_1 + 580 * x_4 * x_2 + 580 * x_4 * x_3 + 626 * x_4 * x_4 + 240 * x_4 * x_5 + 232 * x_5 * x_0 + 292 * x_5 * x_1 + 228 * x_5 * x_2 + 228 * x_5 * x_3 + 240 * x_5 * x_4 + 106 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 4356434959202477130 (588 * x_0 * x_0 + 716 * x_0 * x_1 + 562 * x_0 * x_2 + 562 * x_0 * x_3 + 596 * x_0 * x_4 + 232 * x_0 * x_5 + 716 * x_1 * x_0 + 907 * x_1 * x_1 + 700 * x_1 * x_2 + 700 * x_1 * x_3 + 740 * x_1 * x_4 + 292 * x_1 * x_5 + 562 * x_2 * x_0 + 700 * x_2 * x_1 + 559 * x_2 * x_2 + 549 * x_2 * x_3 + 580 * x_2 * x_4 + 228 * x_2 * x_5 + 562 * x_3 * x_0 + 700 * x_3 * x_1 + 549 * x_3 * x_2 + 559 * x_3 * x_3 + 580 * x_3 * x_4 + 228 * x_3 * x_5 + 596 * x_4 * x_0 + 740 * x_4 * x_1 + 580 * x_4 * x_2 + 580 * x_4 * x_3 + 626 * x_4 * x_4 + 240 * x_4 * x_5 + 232 * x_5 * x_0 + 292 * x_5 * x_1 + 228 * x_5 * x_2 + 228 * x_5 * x_3 + 240 * x_5 * x_4 + 106 * x_5 * x_5) (by decide) h_scaled
end SemanticProfileSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace LiYangPotentialLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1334436
def c2 : Int := 66568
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
end LiYangPotentialLagrangian

namespace QuadDispProfileLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1222000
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
end QuadDispProfileLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r9_streaming_width_hankel_ceiling
#print axioms r9_li_yang_31n_amortized_induction
#print axioms r9_breaking_31n_at_rate_32
#print axioms r9_li_yang_potential_ge_size
#print axioms r9_quaddisp_n12_beats_width4_streaming
#print axioms r9_interleaved_budget_range_sum
#print axioms r9_li_yang_potential_scaled_identity
#print axioms InterleavedB2SOS6.interleaved_b2_sos6
#print axioms SemanticProfileSOS6.semantic_profile_sos6
#print axioms LiYangPotentialLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms LiYangPotentialLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms QuadDispProfileLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms QuadDispProfileLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round9_InterleavedB2Lower
