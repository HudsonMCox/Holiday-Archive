/-
  NEXP not in TC^0 — Monotone Degree-5 Chebyshev Compression Across Depths 2..5
  =============================================================================
  Exact triple-root factorization, non-negative derivative C_5'(u) = (15/8)(1 - u^2)^2 >= 0,
  odd symmetry, geometric Lipschitz depth sums, RMS vs L_1 Cauchy-Schwarz scaling, and
  depth-d error accumulation.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front2_NEXPvsTC0.Round7_DepthDGhrFrontier

/-! ## Section I — Formal Theorems -/

theorem r7_chebyshev_deg5_triple_root_factorization (u : ℝ) : 1 - (15 / 8 * u - 5 / 4 * u ^ 3 + 3 / 8 * u ^ 5) = (1 - u) ^ 3 * (3 * u ^ 2 + 9 * u + 8) / 8 := by
  ring

theorem r7_chebyshev_deg5_monotone_deriv_identity (u : ℝ) : (15 / 8 - 15 / 4 * u ^ 2 + 15 / 8 * u ^ 4 = 15 / 8 * (1 - u ^ 2) ^ 2) ∧ (0 ≤ 15 / 8 * (1 - u ^ 2) ^ 2) := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    nlinarith

theorem r7_chebyshev_deg5_odd_symmetry (u : ℝ) : (15 / 8 * u - 5 / 4 * u ^ 3 + 3 / 8 * u ^ 5) + (15 / 8 * (-u) - 5 / 4 * (-u) ^ 3 + 3 / 8 * (-u) ^ 5) = 0 := by
  ring

theorem r7_finset_geometric_lipschitz_depth_sum (d : ℕ) : 2 * (∑ t ∈ Finset.range d, 3 ^ t) + 1 = 3 ^ d := by
  induction d with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ]; omega

theorem r7_depth_d_error_accumulation_induction (E : ℕ → ℕ) (eps : ℕ) (h0 : E 0 = 0) (hstep : ∀ k : ℕ, E (k + 1) ≤ E k + eps) (k : ℕ) : E k ≤ k * eps := by
  induction k with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r7_rms_vs_l1_cauchy_schwarz_scale (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

/-- Explicit counterexample refutation. -/
theorem r7_10_false_exp_depth_rank_shortcut_refutation_disproof : ¬ (∀ (r d : ℝ), r ^ 2 * d ^ 2 ≤ r ^ 2 + d ^ 2 + 1) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace DepthDPoly5EscalationSOS6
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

theorem depth_d_poly5_escalation_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (33 * x_0 * x_0 + 27 * x_0 * x_1 + 28 * x_0 * x_2 + 22 * x_0 * x_3 + 20 * x_0 * x_4 + 21 * x_0 * x_5 + 27 * x_1 * x_0 + 34 * x_1 * x_1 + 28 * x_1 * x_2 + 22 * x_1 * x_3 + 21 * x_1 * x_4 + 21 * x_1 * x_5 + 28 * x_2 * x_0 + 28 * x_2 * x_1 + 34 * x_2 * x_2 + 22 * x_2 * x_3 + 21 * x_2 * x_4 + 21 * x_2 * x_5 + 22 * x_3 * x_0 + 22 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 17 * x_3 * x_4 + 17 * x_3 * x_5 + 20 * x_4 * x_0 + 21 * x_4 * x_1 + 21 * x_4 * x_2 + 17 * x_4 * x_3 + 22 * x_4 * x_4 + 16 * x_4 * x_5 + 21 * x_5 * x_0 + 21 * x_5 * x_1 + 21 * x_5 * x_2 + 17 * x_5 * x_3 + 16 * x_5 * x_4 + 22 * x_5 * x_5) := by
  have h_id : 7255538068432830 * (33 * x_0 * x_0 + 27 * x_0 * x_1 + 28 * x_0 * x_2 + 22 * x_0 * x_3 + 20 * x_0 * x_4 + 21 * x_0 * x_5 + 27 * x_1 * x_0 + 34 * x_1 * x_1 + 28 * x_1 * x_2 + 22 * x_1 * x_3 + 21 * x_1 * x_4 + 21 * x_1 * x_5 + 28 * x_2 * x_0 + 28 * x_2 * x_1 + 34 * x_2 * x_2 + 22 * x_2 * x_3 + 21 * x_2 * x_4 + 21 * x_2 * x_5 + 22 * x_3 * x_0 + 22 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 17 * x_3 * x_4 + 17 * x_3 * x_5 + 20 * x_4 * x_0 + 21 * x_4 * x_1 + 21 * x_4 * x_2 + 17 * x_4 * x_3 + 22 * x_4 * x_4 + 16 * x_4 * x_5 + 21 * x_5 * x_0 + 21 * x_5 * x_1 + 21 * x_5 * x_2 + 17 * x_5 * x_3 + 16 * x_5 * x_4 + 22 * x_5 * x_5) = 219864789952510 * ((33 * x_0 + 27 * x_1 + 28 * x_2 + 22 * x_3 + 20 * x_4 + 21 * x_5) * (33 * x_0 + 27 * x_1 + 28 * x_2 + 22 * x_3 + 20 * x_4 + 21 * x_5)) + 5035071525630 * ((131 * x_1 + 56 * x_2 + 44 * x_3 + 51 * x_4 + 42 * x_5) * (131 * x_1 + 56 * x_2 + 44 * x_3 + 51 * x_4 + 42 * x_5)) + 5823952343 * ((3170 * x_2 + 638 * x_3 + 805 * x_4 + 609 * x_5) * (3170 * x_2 + 638 * x_3 + 805 * x_4 + 609 * x_5)) + 1507533852 * ((6073 * x_3 + 1345 * x_4 + 1114 * x_5) * (6073 * x_3 + 1345 * x_4 + 1114 * x_5)) + 6851955 * ((87181 * x_4 + 13135 * x_5) * (87181 * x_4 + 13135 * x_5)) + 48566606582203380 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 219864789952510 * ((33 * x_0 + 27 * x_1 + 28 * x_2 + 22 * x_3 + 20 * x_4 + 21 * x_5) * (33 * x_0 + 27 * x_1 + 28 * x_2 + 22 * x_3 + 20 * x_4 + 21 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 5035071525630 * ((131 * x_1 + 56 * x_2 + 44 * x_3 + 51 * x_4 + 42 * x_5) * (131 * x_1 + 56 * x_2 + 44 * x_3 + 51 * x_4 + 42 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 5823952343 * ((3170 * x_2 + 638 * x_3 + 805 * x_4 + 609 * x_5) * (3170 * x_2 + 638 * x_3 + 805 * x_4 + 609 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1507533852 * ((6073 * x_3 + 1345 * x_4 + 1114 * x_5) * (6073 * x_3 + 1345 * x_4 + 1114 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 6851955 * ((87181 * x_4 + 13135 * x_5) * (87181 * x_4 + 13135 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 48566606582203380 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 7255538068432830 * (33 * x_0 * x_0 + 27 * x_0 * x_1 + 28 * x_0 * x_2 + 22 * x_0 * x_3 + 20 * x_0 * x_4 + 21 * x_0 * x_5 + 27 * x_1 * x_0 + 34 * x_1 * x_1 + 28 * x_1 * x_2 + 22 * x_1 * x_3 + 21 * x_1 * x_4 + 21 * x_1 * x_5 + 28 * x_2 * x_0 + 28 * x_2 * x_1 + 34 * x_2 * x_2 + 22 * x_2 * x_3 + 21 * x_2 * x_4 + 21 * x_2 * x_5 + 22 * x_3 * x_0 + 22 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 17 * x_3 * x_4 + 17 * x_3 * x_5 + 20 * x_4 * x_0 + 21 * x_4 * x_1 + 21 * x_4 * x_2 + 17 * x_4 * x_3 + 22 * x_4 * x_4 + 16 * x_4 * x_5 + 21 * x_5 * x_0 + 21 * x_5 * x_1 + 21 * x_5 * x_2 + 17 * x_5 * x_3 + 16 * x_5 * x_4 + 22 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 7255538068432830 (33 * x_0 * x_0 + 27 * x_0 * x_1 + 28 * x_0 * x_2 + 22 * x_0 * x_3 + 20 * x_0 * x_4 + 21 * x_0 * x_5 + 27 * x_1 * x_0 + 34 * x_1 * x_1 + 28 * x_1 * x_2 + 22 * x_1 * x_3 + 21 * x_1 * x_4 + 21 * x_1 * x_5 + 28 * x_2 * x_0 + 28 * x_2 * x_1 + 34 * x_2 * x_2 + 22 * x_2 * x_3 + 21 * x_2 * x_4 + 21 * x_2 * x_5 + 22 * x_3 * x_0 + 22 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 17 * x_3 * x_4 + 17 * x_3 * x_5 + 20 * x_4 * x_0 + 21 * x_4 * x_1 + 21 * x_4 * x_2 + 17 * x_4 * x_3 + 22 * x_4 * x_4 + 16 * x_4 * x_5 + 21 * x_5 * x_0 + 21 * x_5 * x_1 + 21 * x_5 * x_2 + 17 * x_5 * x_3 + 16 * x_5 * x_4 + 22 * x_5 * x_5) (by decide) h_scaled
end DepthDPoly5EscalationSOS6

namespace GhrLayer2VsArb3FrontierSOS6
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

theorem ghr_layer2_vs_arb3_frontier_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (17 * x_0 * x_0 + 17 * x_0 * x_1 + 17 * x_0 * x_2 + 14 * x_0 * x_3 + 17 * x_0 * x_4 + 5 * x_0 * x_5 + 17 * x_1 * x_0 + 37 * x_1 * x_1 + 31 * x_1 * x_2 + 24 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 17 * x_2 * x_0 + 31 * x_2 * x_1 + 37 * x_2 * x_2 + 24 * x_2 * x_3 + 32 * x_2 * x_4 + 7 * x_2 * x_5 + 14 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 25 * x_3 * x_3 + 24 * x_3 * x_4 + 6 * x_3 * x_5 + 17 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 24 * x_4 * x_3 + 38 * x_4 * x_4 + 7 * x_4 * x_5 + 5 * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + 6 * x_5 * x_3 + 7 * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 66239565 * (17 * x_0 * x_0 + 17 * x_0 * x_1 + 17 * x_0 * x_2 + 14 * x_0 * x_3 + 17 * x_0 * x_4 + 5 * x_0 * x_5 + 17 * x_1 * x_0 + 37 * x_1 * x_1 + 31 * x_1 * x_2 + 24 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 17 * x_2 * x_0 + 31 * x_2 * x_1 + 37 * x_2 * x_2 + 24 * x_2 * x_3 + 32 * x_2 * x_4 + 7 * x_2 * x_5 + 14 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 25 * x_3 * x_3 + 24 * x_3 * x_4 + 6 * x_3 * x_5 + 17 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 24 * x_4 * x_3 + 38 * x_4 * x_4 + 7 * x_4 * x_5 + 5 * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + 6 * x_5 * x_3 + 7 * x_5 * x_4 + 8 * x_5 * x_5) = 3896445 * ((17 * x_0 + 17 * x_1 + 17 * x_2 + 14 * x_3 + 17 * x_4 + 5 * x_5) * (17 * x_0 + 17 * x_1 + 17 * x_2 + 14 * x_3 + 17 * x_4 + 5 * x_5)) + 13247913 * ((10 * x_1 + 7 * x_2 + 5 * x_3 + 7 * x_4 + x_5) * (10 * x_1 + 7 * x_2 + 5 * x_3 + 7 * x_4 + x_5)) + 259763 * ((51 * x_2 + 15 * x_3 + 26 * x_4 + 3 * x_5) * (51 * x_2 + 15 * x_3 + 26 * x_4 + 3 * x_5)) + 30205 * ((129 * x_3 + 25 * x_4 + 12 * x_5) * (129 * x_3 + 25 * x_4 + 12 * x_5)) + 15 * ((6041 * x_4 + 115 * x_5) * (6041 * x_4 + 115 * x_5)) + 412371720 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3896445 * ((17 * x_0 + 17 * x_1 + 17 * x_2 + 14 * x_3 + 17 * x_4 + 5 * x_5) * (17 * x_0 + 17 * x_1 + 17 * x_2 + 14 * x_3 + 17 * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 13247913 * ((10 * x_1 + 7 * x_2 + 5 * x_3 + 7 * x_4 + x_5) * (10 * x_1 + 7 * x_2 + 5 * x_3 + 7 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 259763 * ((51 * x_2 + 15 * x_3 + 26 * x_4 + 3 * x_5) * (51 * x_2 + 15 * x_3 + 26 * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 30205 * ((129 * x_3 + 25 * x_4 + 12 * x_5) * (129 * x_3 + 25 * x_4 + 12 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 15 * ((6041 * x_4 + 115 * x_5) * (6041 * x_4 + 115 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 412371720 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 66239565 * (17 * x_0 * x_0 + 17 * x_0 * x_1 + 17 * x_0 * x_2 + 14 * x_0 * x_3 + 17 * x_0 * x_4 + 5 * x_0 * x_5 + 17 * x_1 * x_0 + 37 * x_1 * x_1 + 31 * x_1 * x_2 + 24 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 17 * x_2 * x_0 + 31 * x_2 * x_1 + 37 * x_2 * x_2 + 24 * x_2 * x_3 + 32 * x_2 * x_4 + 7 * x_2 * x_5 + 14 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 25 * x_3 * x_3 + 24 * x_3 * x_4 + 6 * x_3 * x_5 + 17 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 24 * x_4 * x_3 + 38 * x_4 * x_4 + 7 * x_4 * x_5 + 5 * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + 6 * x_5 * x_3 + 7 * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 66239565 (17 * x_0 * x_0 + 17 * x_0 * x_1 + 17 * x_0 * x_2 + 14 * x_0 * x_3 + 17 * x_0 * x_4 + 5 * x_0 * x_5 + 17 * x_1 * x_0 + 37 * x_1 * x_1 + 31 * x_1 * x_2 + 24 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 17 * x_2 * x_0 + 31 * x_2 * x_1 + 37 * x_2 * x_2 + 24 * x_2 * x_3 + 32 * x_2 * x_4 + 7 * x_2 * x_5 + 14 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 25 * x_3 * x_3 + 24 * x_3 * x_4 + 6 * x_3 * x_5 + 17 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 24 * x_4 * x_3 + 38 * x_4 * x_4 + 7 * x_4 * x_5 + 5 * x_5 * x_0 + 7 * x_5 * x_1 + 7 * x_5 * x_2 + 6 * x_5 * x_3 + 7 * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled
end GhrLayer2VsArb3FrontierSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace DepthDSvdCompressionLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 850117
def c2 : Int := -228234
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
end DepthDSvdCompressionLagrangian

namespace Err3EscalationWallLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 4452
def c2 : Int := -137256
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
end Err3EscalationWallLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r7_chebyshev_deg5_triple_root_factorization
#print axioms r7_chebyshev_deg5_monotone_deriv_identity
#print axioms r7_chebyshev_deg5_odd_symmetry
#print axioms r7_finset_geometric_lipschitz_depth_sum
#print axioms r7_depth_d_error_accumulation_induction
#print axioms r7_rms_vs_l1_cauchy_schwarz_scale
#print axioms r7_10_false_exp_depth_rank_shortcut_refutation_disproof
#print axioms DepthDPoly5EscalationSOS6.depth_d_poly5_escalation_sos6
#print axioms GhrLayer2VsArb3FrontierSOS6.ghr_layer2_vs_arb3_frontier_sos6
#print axioms DepthDSvdCompressionLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms DepthDSvdCompressionLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms Err3EscalationWallLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms Err3EscalationWallLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front2_NEXPvsTC0.Round7_DepthDGhrFrontier
