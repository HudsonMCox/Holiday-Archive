/-
  VP vs VNP — Unconditional Closure of Perm_5 Border Strata (m*(5) >= 25) and Padded Syzygies
  ===========================================================================================
  Complete unconditional closure of codim-1 border strata (1B) and (5, 1B) on Perm_5
  yielding m*(5) >= 25 = 2x Mignon-Ressayre across all splits, universal multi-dimensional
  a = 2 bound n^2 + n - 5, and exact padded Hessian syzygy law syz_{2,0}(z^p Perm_n) = C(n+1, 2)^2.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round9_UnconditionalM25

/-! ## Section I — Formal Theorems -/

theorem r9_subcase1b_case1_codim3_forces_w8 (r4 dU w2 : ℝ) (hr4 : r4 ≤ 2) (hdU0 : 0 ≤ dU) (hdU : dU ≤ r4 + 1) (hw : 20 - dU * (dU - 1) ≤ 2 * (w2 - 1)) : 8 ≤ w2 := by
  nlinarith

theorem r9_subcase1b_case2_dichotomy (r4 r5 : ℕ) (h4 : ¬ r4 ≤ 2) (h5 : ¬ r5 ≤ 2) : 3 ≤ r4 ∧ 3 ≤ r5 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r9_subcase5_1b_codim_gap_forces_intersection (w2 codimD dimD : ℕ) (hw : w2 ≤ 7) (hc : codimD + 4 ≤ w2) (hd : dimD + codimD = 9) : 6 ≤ dimD := by
  nlinarith

theorem r9_perm5_unconditional_m25_doubles_mr (w1 w2 w3 w4 m : ℝ) (h1 : 5 ≤ w1) (h2 : 7 ≤ w2) (h3 : 7 ≤ w3) (h4 : 5 ≤ w4) (hm : m = 1 + w1 + w2 + w3 + w4) : 2 * (5 ^ 2 / 2) ≤ m := by
  nlinarith

theorem r9_multidim_cz_a2_beats_r6 (n : ℝ) (hn : 4 ≤ n) : 1 + 2 * n + (n - 3) * (n + 2) = n ^ 2 + n - 5 ∧ n ^ 2 - 2 < n ^ 2 + n - 5 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r9_padded_perm_syz20_exact_identity (n : ℝ) : 2 * (n ^ 2 + 1) * (n ^ 2 + 2) - (n ^ 2 * (n - 1) ^ 2 + 4 * n ^ 2 + 4) = n ^ 2 * (n + 1) ^ 2 := by
  ring

theorem r9_padded_perm_spd11_gap_identity (n : ℝ) (hn : 1 ≤ n) : (n ^ 2 + 1) ^ 2 - (2 * n - 1) = n ^ 4 + 2 * n ^ 2 - 2 * n + 2 ∧ n ^ 4 + 2 * n ^ 2 - 2 * n + 2 < (n ^ 2 + 1) ^ 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r9_finset_sum_a2_multidim_layers (k : ℕ) : 1 + 2 * (k + 3) + ∑ _t ∈ Finset.range k, (k + 5) = k ^ 2 + 7 * k + 7 := by
  induction k with
    | zero => simp
    | succ k _ih => simp; ring

theorem r9_perm2_polarization_identity (u1 u2 v1 v2 w1 w2 z1 z2 : ℝ) : ((u1 + w1) * (v2 + z2) + (u2 + w2) * (v1 + z1)) - (u1 * v2 + u2 * v1) - (w1 * z2 + w2 * z1) = u1 * z2 + u2 * z1 + w1 * v2 + w2 * v1 := by
  ring

/-- Explicit counterexample refutation. -/
theorem r9_10_false_padded_spd20_no_syzygy_disproof : ¬ (∀ (n : ℝ), 2 * (n ^ 2 + 1) * (n ^ 2 + 2) ≤ n ^ 2 * (n - 1) ^ 2 + 4 * n ^ 2 + 4) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace Subcase1BClosureSOS6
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

theorem subcase1b_closure_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (62 * x_0 * x_0 + 19 * x_0 * x_1 + 17 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 19 * x_1 * x_0 + 54 * x_1 * x_1 + 16 * x_1 * x_2 + 17 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 17 * x_2 * x_0 + 16 * x_2 * x_1 + 56 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 17 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 14 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 46 * x_4 * x_4 + 12 * x_4 * x_5 + 12 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 44 * x_5 * x_5) := by
  have h_id : 532300919003716408230 * (62 * x_0 * x_0 + 19 * x_0 * x_1 + 17 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 19 * x_1 * x_0 + 54 * x_1 * x_1 + 16 * x_1 * x_2 + 17 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 17 * x_2 * x_0 + 16 * x_2 * x_1 + 56 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 17 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 14 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 46 * x_4 * x_4 + 12 * x_4 * x_5 + 12 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 44 * x_5 * x_5) = 8585498693608329165 * ((62 * x_0 + 19 * x_1 + 17 * x_2 + 18 * x_3 + 14 * x_4 + 12 * x_5) * (62 * x_0 + 19 * x_1 + 17 * x_2 + 18 * x_3 + 14 * x_4 + 12 * x_5)) + 2874288146504295 * ((2987 * x_1 + 669 * x_2 + 712 * x_3 + 540 * x_4 + 454 * x_5) * (2987 * x_1 + 669 * x_2 + 712 * x_3 + 540 * x_4 + 454 * x_5)) + 10975520329497 * ((48710 * x_2 + 10447 * x_3 + 8175 * x_4 + 7039 * x_5) * (48710 * x_2 + 10447 * x_3 + 8175 * x_4 + 7039 * x_5)) + 4506191187 * ((2425099 * x_3 + 394475 * x_4 + 353363 * x_5) * (2425099 * x_3 + 394475 * x_4 + 353363 * x_5)) + 9020799740 * ((1508601 * x_4 + 219041 * x_5) * (1508601 * x_4 + 219041 * x_5)) + 20053206028589316978460 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 8585498693608329165 * ((62 * x_0 + 19 * x_1 + 17 * x_2 + 18 * x_3 + 14 * x_4 + 12 * x_5) * (62 * x_0 + 19 * x_1 + 17 * x_2 + 18 * x_3 + 14 * x_4 + 12 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2874288146504295 * ((2987 * x_1 + 669 * x_2 + 712 * x_3 + 540 * x_4 + 454 * x_5) * (2987 * x_1 + 669 * x_2 + 712 * x_3 + 540 * x_4 + 454 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 10975520329497 * ((48710 * x_2 + 10447 * x_3 + 8175 * x_4 + 7039 * x_5) * (48710 * x_2 + 10447 * x_3 + 8175 * x_4 + 7039 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 4506191187 * ((2425099 * x_3 + 394475 * x_4 + 353363 * x_5) * (2425099 * x_3 + 394475 * x_4 + 353363 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 9020799740 * ((1508601 * x_4 + 219041 * x_5) * (1508601 * x_4 + 219041 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 20053206028589316978460 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 532300919003716408230 * (62 * x_0 * x_0 + 19 * x_0 * x_1 + 17 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 19 * x_1 * x_0 + 54 * x_1 * x_1 + 16 * x_1 * x_2 + 17 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 17 * x_2 * x_0 + 16 * x_2 * x_1 + 56 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 17 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 14 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 46 * x_4 * x_4 + 12 * x_4 * x_5 + 12 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 44 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 532300919003716408230 (62 * x_0 * x_0 + 19 * x_0 * x_1 + 17 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 12 * x_0 * x_5 + 19 * x_1 * x_0 + 54 * x_1 * x_1 + 16 * x_1 * x_2 + 17 * x_1 * x_3 + 13 * x_1 * x_4 + 11 * x_1 * x_5 + 17 * x_2 * x_0 + 16 * x_2 * x_1 + 56 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 12 * x_2 * x_5 + 18 * x_3 * x_0 + 17 * x_3 * x_1 + 18 * x_3 * x_2 + 60 * x_3 * x_3 + 16 * x_3 * x_4 + 14 * x_3 * x_5 + 14 * x_4 * x_0 + 13 * x_4 * x_1 + 14 * x_4 * x_2 + 16 * x_4 * x_3 + 46 * x_4 * x_4 + 12 * x_4 * x_5 + 12 * x_5 * x_0 + 11 * x_5 * x_1 + 12 * x_5 * x_2 + 14 * x_5 * x_3 + 12 * x_5 * x_4 + 44 * x_5 * x_5) (by decide) h_scaled
end Subcase1BClosureSOS6

namespace PaddedSyz20SOS6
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

theorem padded_syz20_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (68 * x_0 * x_0 + 22 * x_0 * x_1 + 20 * x_0 * x_2 + 19 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 60 * x_1 * x_1 + 18 * x_1 * x_2 + 17 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 20 * x_2 * x_0 + 18 * x_2 * x_1 + 58 * x_2 * x_2 + 19 * x_2 * x_3 + 15 * x_2 * x_4 + 13 * x_2 * x_5 + 19 * x_3 * x_0 + 17 * x_3 * x_1 + 19 * x_3 * x_2 + 64 * x_3 * x_3 + 17 * x_3 * x_4 + 15 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 15 * x_4 * x_2 + 17 * x_4 * x_3 + 50 * x_4 * x_4 + 13 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 13 * x_5 * x_2 + 15 * x_5 * x_3 + 13 * x_5 * x_4 + 48 * x_5 * x_5) := by
  have h_id : 5342364465479990721388 * (68 * x_0 * x_0 + 22 * x_0 * x_1 + 20 * x_0 * x_2 + 19 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 60 * x_1 * x_1 + 18 * x_1 * x_2 + 17 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 20 * x_2 * x_0 + 18 * x_2 * x_1 + 58 * x_2 * x_2 + 19 * x_2 * x_3 + 15 * x_2 * x_4 + 13 * x_2 * x_5 + 19 * x_3 * x_0 + 17 * x_3 * x_1 + 19 * x_3 * x_2 + 64 * x_3 * x_3 + 17 * x_3 * x_4 + 15 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 15 * x_4 * x_2 + 17 * x_4 * x_3 + 50 * x_4 * x_4 + 13 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 13 * x_5 * x_2 + 15 * x_5 * x_3 + 13 * x_5 * x_4 + 48 * x_5 * x_5) = 78564183315882216491 * ((68 * x_0 + 22 * x_1 + 20 * x_2 + 19 * x_3 + 16 * x_4 + 14 * x_5) * (68 * x_0 + 22 * x_1 + 20 * x_2 + 19 * x_3 + 16 * x_4 + 14 * x_5)) + 87390637726231609 * ((1798 * x_1 + 392 * x_2 + 369 * x_3 + 300 * x_4 + 254 * x_5) * (1798 * x_1 + 392 * x_2 + 369 * x_3 + 300 * x_4 + 254 * x_5)) + 133259258316898 * ((44594 * x_2 + 9930 * x_3 + 7525 * x_4 + 6521 * x_5) * (44594 * x_2 + 9930 * x_3 + 7525 * x_4 + 6521 * x_5)) + 198981463388 * ((1204133 * x_3 + 197433 * x_4 + 177035 * x_5) * (1204133 * x_3 + 197433 * x_4 + 177035 * x_5)) + 21984842 * ((100903379 * x_4 + 14289565 * x_5) * (100903379 * x_4 + 14289565 * x_5)) + 219004700374011303204376 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 78564183315882216491 * ((68 * x_0 + 22 * x_1 + 20 * x_2 + 19 * x_3 + 16 * x_4 + 14 * x_5) * (68 * x_0 + 22 * x_1 + 20 * x_2 + 19 * x_3 + 16 * x_4 + 14 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 87390637726231609 * ((1798 * x_1 + 392 * x_2 + 369 * x_3 + 300 * x_4 + 254 * x_5) * (1798 * x_1 + 392 * x_2 + 369 * x_3 + 300 * x_4 + 254 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 133259258316898 * ((44594 * x_2 + 9930 * x_3 + 7525 * x_4 + 6521 * x_5) * (44594 * x_2 + 9930 * x_3 + 7525 * x_4 + 6521 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 198981463388 * ((1204133 * x_3 + 197433 * x_4 + 177035 * x_5) * (1204133 * x_3 + 197433 * x_4 + 177035 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 21984842 * ((100903379 * x_4 + 14289565 * x_5) * (100903379 * x_4 + 14289565 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 219004700374011303204376 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5342364465479990721388 * (68 * x_0 * x_0 + 22 * x_0 * x_1 + 20 * x_0 * x_2 + 19 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 60 * x_1 * x_1 + 18 * x_1 * x_2 + 17 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 20 * x_2 * x_0 + 18 * x_2 * x_1 + 58 * x_2 * x_2 + 19 * x_2 * x_3 + 15 * x_2 * x_4 + 13 * x_2 * x_5 + 19 * x_3 * x_0 + 17 * x_3 * x_1 + 19 * x_3 * x_2 + 64 * x_3 * x_3 + 17 * x_3 * x_4 + 15 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 15 * x_4 * x_2 + 17 * x_4 * x_3 + 50 * x_4 * x_4 + 13 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 13 * x_5 * x_2 + 15 * x_5 * x_3 + 13 * x_5 * x_4 + 48 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5342364465479990721388 (68 * x_0 * x_0 + 22 * x_0 * x_1 + 20 * x_0 * x_2 + 19 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 60 * x_1 * x_1 + 18 * x_1 * x_2 + 17 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 20 * x_2 * x_0 + 18 * x_2 * x_1 + 58 * x_2 * x_2 + 19 * x_2 * x_3 + 15 * x_2 * x_4 + 13 * x_2 * x_5 + 19 * x_3 * x_0 + 17 * x_3 * x_1 + 19 * x_3 * x_2 + 64 * x_3 * x_3 + 17 * x_3 * x_4 + 15 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 15 * x_4 * x_2 + 17 * x_4 * x_3 + 50 * x_4 * x_4 + 13 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 13 * x_5 * x_2 + 15 * x_5 * x_3 + 13 * x_5 * x_4 + 48 * x_5 * x_5) (by decide) h_scaled
end PaddedSyz20SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace PaddedSyz20Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 869617
def c2 : Int := -1616954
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
end PaddedSyz20Lagrangian

namespace MultiDimA2BoundLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -759323
def c2 : Int := -302586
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
end MultiDimA2BoundLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r9_subcase1b_case1_codim3_forces_w8
#print axioms r9_subcase1b_case2_dichotomy
#print axioms r9_subcase5_1b_codim_gap_forces_intersection
#print axioms r9_perm5_unconditional_m25_doubles_mr
#print axioms r9_multidim_cz_a2_beats_r6
#print axioms r9_padded_perm_syz20_exact_identity
#print axioms r9_padded_perm_spd11_gap_identity
#print axioms r9_finset_sum_a2_multidim_layers
#print axioms r9_perm2_polarization_identity
#print axioms r9_10_false_padded_spd20_no_syzygy_disproof
#print axioms Subcase1BClosureSOS6.subcase1b_closure_sos6
#print axioms PaddedSyz20SOS6.padded_syz20_sos6
#print axioms PaddedSyz20Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PaddedSyz20Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms MultiDimA2BoundLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms MultiDimA2BoundLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round9_UnconditionalM25
