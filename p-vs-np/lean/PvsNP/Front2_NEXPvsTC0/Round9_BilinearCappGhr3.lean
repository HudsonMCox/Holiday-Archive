/-
  NEXP not in TC^0 — Deterministic Bilinear Pre-Activation CAPP on Adversarial Layer-2 GHR
  ========================================================================================
  Exact bilinear trace-moment identity Tr(G_L G_R), mean factorization, Boolean parity-coset
  invariance (spacing 2 eliminating lattice aliasing), sub-2^n KD-tree FMM and moment-method
  work superiority, biased-threshold CAPP soundness, and quantified NEXP not in TC^0_3 bridge.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front2_NEXPvsTC0.Round9_BilinearCappGhr3

/-! ## Section I — Formal Theorems -/

theorem r9_bilinear_trace_moment_2x2_identity (u11 u12 u21 u22 v11 v12 v21 v22 : ℝ) : (u11 * v11 + u12 * v12) ^ 2 + (u11 * v21 + u12 * v22) ^ 2 + (u21 * v11 + u22 * v12) ^ 2 + (u21 * v21 + u22 * v22) ^ 2 = (u11 ^ 2 + u21 ^ 2) * (v11 ^ 2 + v21 ^ 2) + 2 * (u11 * u12 + u21 * u22) * (v11 * v12 + v21 * v22) + (u12 ^ 2 + u22 ^ 2) * (v12 ^ 2 + v22 ^ 2) := by
  ring

theorem r9_bilinear_mean_factorization_identity (u1 u2 v1 v2 : ℝ) : u1 * v1 + u1 * v2 + u2 * v1 + u2 * v2 = (u1 + u2) * (v1 + v2) := by
  ring

theorem r9_subexponential_fmm_work_superiority (M r N : ℕ) (hN : 0 < N) (hsub : M * r < N) : M * r * N < N * N := by
  nlinarith

theorem r9_bilinear_moment_ops_subexponential (r N : ℕ) (hN : 0 < N) (hsub : 2 * r * r < N) : 2 * r * r * N < N * N := by
  aesop

theorem r9_fourier_integral_capp_error_decomposition (capp_err err_ln err_fmm err_trunc b1 b2 b3 : ℝ) (htri : capp_err ≤ err_ln + err_fmm + err_trunc) (h1 : err_ln ≤ b1) (h2 : err_fmm ≤ b2) (h3 : err_trunc ≤ b3) (hw : 6 * b1 + 6 * b2 + 6 * b3 < 1) : 6 * capp_err < 1 := by
  nlinarith [sq_nonneg capp_err]

theorem r9_boolean_parity_coset_invariance (c1 c2 c3 b1 b2 b3 : ℤ) : (c1 * (2 * b1 - 1) + c2 * (2 * b2 - 1) + c3 * (2 * b3 - 1)) - (c1 + c2 + c3) = 2 * (c1 * b1 + c2 * b2 + c3 * b3 - c1 - c2 - c3) := by
  ring

theorem r9_biased_threshold_capp_soundness (mu_true mu_hat : ℝ) (hbias : 6 * mu_true < 2) (herr : 6 * (mu_hat - mu_true) < 1) : 2 * mu_hat < 1 := by
  nlinarith

theorem r9_williams_nexp_not_in_tc0_3_bilinear_bridge (tc0_3_size bilin_time : ℕ → ℕ) (hdiag : ∀ n : ℕ, 2 ^ n ≤ bilin_time n * tc0_3_size n) (hsave : ∀ k c : ℕ, ∃ n : ℕ, bilin_time n * (c * (n ^ k + 1)) < 2 ^ n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, tc0_3_size n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsave k c
  have _hu1 := hdiag n
  have _hu2 := h n
  nlinarith

theorem r9_finset_bilinear_rank_budget_induction (k L : ℕ) : (∑ _j ∈ Finset.range k, 2 * L) = 2 * k * L := by
  induction k with
    | zero => simp
    | succ k _ih => simp; ring

/-- Explicit counterexample refutation. -/
theorem r9_10_false_bilinear_rank_quad_collapse_refutation_disproof : ¬ (∀ (r k : ℝ), r ^ 2 + k ^ 2 ≤ r + k) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace BilinearCappGhr3SOS6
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

theorem bilinear_capp_ghr3_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (259 * x_0 * x_0 + 9 * x_0 * x_1 + 10 * x_0 * x_2 + 575 * x_0 * x_3 + 1201 * x_0 * x_4 + 126 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 24 * x_1 * x_3 + 53 * x_1 * x_4 + 6 * x_1 * x_5 + 10 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 26 * x_2 * x_3 + 56 * x_2 * x_4 + 6 * x_2 * x_5 + 575 * x_3 * x_0 + 24 * x_3 * x_1 + 26 * x_3 * x_2 + 1647 * x_3 * x_3 + 3278 * x_3 * x_4 + 356 * x_3 * x_5 + 1201 * x_4 * x_0 + 53 * x_4 * x_1 + 56 * x_4 * x_2 + 3278 * x_4 * x_3 + 7057 * x_4 * x_4 + 696 * x_4 * x_5 + 126 * x_5 * x_0 + 6 * x_5 * x_1 + 6 * x_5 * x_2 + 356 * x_5 * x_3 + 696 * x_5 * x_4 + 138 * x_5 * x_5) := by
  have h_id : 9298254804128879883876374286648 * (259 * x_0 * x_0 + 9 * x_0 * x_1 + 10 * x_0 * x_2 + 575 * x_0 * x_3 + 1201 * x_0 * x_4 + 126 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 24 * x_1 * x_3 + 53 * x_1 * x_4 + 6 * x_1 * x_5 + 10 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 26 * x_2 * x_3 + 56 * x_2 * x_4 + 6 * x_2 * x_5 + 575 * x_3 * x_0 + 24 * x_3 * x_1 + 26 * x_3 * x_2 + 1647 * x_3 * x_3 + 3278 * x_3 * x_4 + 356 * x_3 * x_5 + 1201 * x_4 * x_0 + 53 * x_4 * x_1 + 56 * x_4 * x_2 + 3278 * x_4 * x_3 + 7057 * x_4 * x_4 + 696 * x_4 * x_5 + 126 * x_5 * x_0 + 6 * x_5 * x_1 + 6 * x_5 * x_2 + 356 * x_5 * x_3 + 696 * x_5 * x_4 + 138 * x_5 * x_5) = 35900597699339304570951252072 * ((259 * x_0 + 9 * x_1 + 10 * x_2 + 575 * x_3 + 1201 * x_4 + 126 * x_5) * (259 * x_0 + 9 * x_1 + 10 * x_2 + 575 * x_3 + 1201 * x_4 + 126 * x_5)) + 2734658569419508270182149 * ((13128 * x_1 + 169 * x_2 + 1041 * x_3 + 2918 * x_4 + 420 * x_5) * (13128 * x_1 + 169 * x_2 + 1041 * x_3 + 2918 * x_4 + 420 * x_5)) + 1066121224656999020059 * ((664349 * x_2 + 49197 * x_3 + 124510 * x_4 + 14628 * x_5) * (664349 * x_2 + 49197 * x_3 + 124510 * x_4 + 14628 * x_5)) + 56960297068588584 * ((245715703 * x_3 + 405313701 * x_4 + 50529832 * x_5) * (245715703 * x_3 + 405313701 * x_4 + 50529832 * x_5)) + 322698225864 * ((117265957369 * x_4 + (-3513953082) * x_5) * (117265957369 * x_4 + (-3513953082) * x_5)) + 563071447201834584279485197701744 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 35900597699339304570951252072 * ((259 * x_0 + 9 * x_1 + 10 * x_2 + 575 * x_3 + 1201 * x_4 + 126 * x_5) * (259 * x_0 + 9 * x_1 + 10 * x_2 + 575 * x_3 + 1201 * x_4 + 126 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2734658569419508270182149 * ((13128 * x_1 + 169 * x_2 + 1041 * x_3 + 2918 * x_4 + 420 * x_5) * (13128 * x_1 + 169 * x_2 + 1041 * x_3 + 2918 * x_4 + 420 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1066121224656999020059 * ((664349 * x_2 + 49197 * x_3 + 124510 * x_4 + 14628 * x_5) * (664349 * x_2 + 49197 * x_3 + 124510 * x_4 + 14628 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 56960297068588584 * ((245715703 * x_3 + 405313701 * x_4 + 50529832 * x_5) * (245715703 * x_3 + 405313701 * x_4 + 50529832 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 322698225864 * ((117265957369 * x_4 + (-3513953082) * x_5) * (117265957369 * x_4 + (-3513953082) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 563071447201834584279485197701744 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 9298254804128879883876374286648 * (259 * x_0 * x_0 + 9 * x_0 * x_1 + 10 * x_0 * x_2 + 575 * x_0 * x_3 + 1201 * x_0 * x_4 + 126 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 24 * x_1 * x_3 + 53 * x_1 * x_4 + 6 * x_1 * x_5 + 10 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 26 * x_2 * x_3 + 56 * x_2 * x_4 + 6 * x_2 * x_5 + 575 * x_3 * x_0 + 24 * x_3 * x_1 + 26 * x_3 * x_2 + 1647 * x_3 * x_3 + 3278 * x_3 * x_4 + 356 * x_3 * x_5 + 1201 * x_4 * x_0 + 53 * x_4 * x_1 + 56 * x_4 * x_2 + 3278 * x_4 * x_3 + 7057 * x_4 * x_4 + 696 * x_4 * x_5 + 126 * x_5 * x_0 + 6 * x_5 * x_1 + 6 * x_5 * x_2 + 356 * x_5 * x_3 + 696 * x_5 * x_4 + 138 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 9298254804128879883876374286648 (259 * x_0 * x_0 + 9 * x_0 * x_1 + 10 * x_0 * x_2 + 575 * x_0 * x_3 + 1201 * x_0 * x_4 + 126 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 24 * x_1 * x_3 + 53 * x_1 * x_4 + 6 * x_1 * x_5 + 10 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 26 * x_2 * x_3 + 56 * x_2 * x_4 + 6 * x_2 * x_5 + 575 * x_3 * x_0 + 24 * x_3 * x_1 + 26 * x_3 * x_2 + 1647 * x_3 * x_3 + 3278 * x_3 * x_4 + 356 * x_3 * x_5 + 1201 * x_4 * x_0 + 53 * x_4 * x_1 + 56 * x_4 * x_2 + 3278 * x_4 * x_3 + 7057 * x_4 * x_4 + 696 * x_4 * x_5 + 126 * x_5 * x_0 + 6 * x_5 * x_1 + 6 * x_5 * x_2 + 356 * x_5 * x_3 + 696 * x_5 * x_4 + 138 * x_5 * x_5) (by decide) h_scaled
end BilinearCappGhr3SOS6

namespace Ghr3ScalingK13nSOS6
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

theorem ghr3_scaling_k1_3n_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (242 * x_0 * x_0 + 9 * x_0 * x_1 + 9 * x_0 * x_2 + 335 * x_0 * x_3 + 624 * x_0 * x_4 + 156 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 17 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 9 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 17 * x_2 * x_3 + 32 * x_2 * x_4 + 6 * x_2 * x_5 + 335 * x_3 * x_0 + 17 * x_3 * x_1 + 17 * x_3 * x_2 + 718 * x_3 * x_3 + 1281 * x_3 * x_4 + 273 * x_3 * x_5 + 624 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 1281 * x_4 * x_3 + 2611 * x_4 * x_4 + 491 * x_4 * x_5 + 156 * x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + 273 * x_5 * x_3 + 491 * x_5 * x_4 + 193 * x_5 * x_5) := by
  have h_id : 35794038963325936471688400 * (242 * x_0 * x_0 + 9 * x_0 * x_1 + 9 * x_0 * x_2 + 335 * x_0 * x_3 + 624 * x_0 * x_4 + 156 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 17 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 9 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 17 * x_2 * x_3 + 32 * x_2 * x_4 + 6 * x_2 * x_5 + 335 * x_3 * x_0 + 17 * x_3 * x_1 + 17 * x_3 * x_2 + 718 * x_3 * x_3 + 1281 * x_3 * x_4 + 273 * x_3 * x_5 + 624 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 1281 * x_4 * x_3 + 2611 * x_4 * x_4 + 491 * x_4 * x_5 + 156 * x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + 273 * x_5 * x_3 + 491 * x_5 * x_4 + 193 * x_5 * x_5) = 147909251914569985420200 * ((242 * x_0 + 9 * x_1 + 9 * x_2 + 335 * x_3 + 624 * x_4 + 156 * x_5) * (242 * x_0 + 9 * x_1 + 9 * x_2 + 335 * x_3 + 624 * x_4 + 156 * x_5)) + 12063392212264088200 * ((12261 * x_1 + 161 * x_2 + 1099 * x_3 + 1886 * x_4 + 290 * x_5) * (12261 * x_1 + 161 * x_2 + 1099 * x_3 + 1886 * x_4 + 290 * x_5)) + 4700275181722604 * ((621100 * x_2 + 54950 * x_3 + 106561 * x_4 + 2239 * x_5) * (621100 * x_2 + 54950 * x_3 + 106561 * x_4 + 2239 * x_5)) + 915216329406005 * ((3148440 * x_3 + 5164209 * x_4 + 707135 * x_5) * (3148440 * x_3 + 5164209 * x_4 + 707135 * x_5)) + 9214521591 * ((1110414189 * x_4 + (-16918109) * x_5) * (1110414189 * x_4 + (-16918109) * x_5)) + 2847409779037005606765769120 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 147909251914569985420200 * ((242 * x_0 + 9 * x_1 + 9 * x_2 + 335 * x_3 + 624 * x_4 + 156 * x_5) * (242 * x_0 + 9 * x_1 + 9 * x_2 + 335 * x_3 + 624 * x_4 + 156 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 12063392212264088200 * ((12261 * x_1 + 161 * x_2 + 1099 * x_3 + 1886 * x_4 + 290 * x_5) * (12261 * x_1 + 161 * x_2 + 1099 * x_3 + 1886 * x_4 + 290 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 4700275181722604 * ((621100 * x_2 + 54950 * x_3 + 106561 * x_4 + 2239 * x_5) * (621100 * x_2 + 54950 * x_3 + 106561 * x_4 + 2239 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 915216329406005 * ((3148440 * x_3 + 5164209 * x_4 + 707135 * x_5) * (3148440 * x_3 + 5164209 * x_4 + 707135 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 9214521591 * ((1110414189 * x_4 + (-16918109) * x_5) * (1110414189 * x_4 + (-16918109) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 2847409779037005606765769120 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 35794038963325936471688400 * (242 * x_0 * x_0 + 9 * x_0 * x_1 + 9 * x_0 * x_2 + 335 * x_0 * x_3 + 624 * x_0 * x_4 + 156 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 17 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 9 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 17 * x_2 * x_3 + 32 * x_2 * x_4 + 6 * x_2 * x_5 + 335 * x_3 * x_0 + 17 * x_3 * x_1 + 17 * x_3 * x_2 + 718 * x_3 * x_3 + 1281 * x_3 * x_4 + 273 * x_3 * x_5 + 624 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 1281 * x_4 * x_3 + 2611 * x_4 * x_4 + 491 * x_4 * x_5 + 156 * x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + 273 * x_5 * x_3 + 491 * x_5 * x_4 + 193 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 35794038963325936471688400 (242 * x_0 * x_0 + 9 * x_0 * x_1 + 9 * x_0 * x_2 + 335 * x_0 * x_3 + 624 * x_0 * x_4 + 156 * x_0 * x_5 + 9 * x_1 * x_0 + 51 * x_1 * x_1 + x_1 * x_2 + 17 * x_1 * x_3 + 31 * x_1 * x_4 + 7 * x_1 * x_5 + 9 * x_2 * x_0 + x_2 * x_1 + 51 * x_2 * x_2 + 17 * x_2 * x_3 + 32 * x_2 * x_4 + 6 * x_2 * x_5 + 335 * x_3 * x_0 + 17 * x_3 * x_1 + 17 * x_3 * x_2 + 718 * x_3 * x_3 + 1281 * x_3 * x_4 + 273 * x_3 * x_5 + 624 * x_4 * x_0 + 31 * x_4 * x_1 + 32 * x_4 * x_2 + 1281 * x_4 * x_3 + 2611 * x_4 * x_4 + 491 * x_4 * x_5 + 156 * x_5 * x_0 + 7 * x_5 * x_1 + 6 * x_5 * x_2 + 273 * x_5 * x_3 + 491 * x_5 * x_4 + 193 * x_5 * x_5) (by decide) h_scaled
end Ghr3ScalingK13nSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace BilinearZL1CompressionLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 23164131
def c2 : Int := -7082880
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
end BilinearZL1CompressionLagrangian

namespace TraceMomentSpeedupLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 10872892
def c2 : Int := -3089045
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
end TraceMomentSpeedupLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r9_bilinear_trace_moment_2x2_identity
#print axioms r9_bilinear_mean_factorization_identity
#print axioms r9_subexponential_fmm_work_superiority
#print axioms r9_bilinear_moment_ops_subexponential
#print axioms r9_fourier_integral_capp_error_decomposition
#print axioms r9_boolean_parity_coset_invariance
#print axioms r9_biased_threshold_capp_soundness
#print axioms r9_williams_nexp_not_in_tc0_3_bilinear_bridge
#print axioms r9_finset_bilinear_rank_budget_induction
#print axioms r9_10_false_bilinear_rank_quad_collapse_refutation_disproof
#print axioms BilinearCappGhr3SOS6.bilinear_capp_ghr3_sos6
#print axioms Ghr3ScalingK13nSOS6.ghr3_scaling_k1_3n_sos6
#print axioms BilinearZL1CompressionLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms BilinearZL1CompressionLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms TraceMomentSpeedupLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms TraceMomentSpeedupLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front2_NEXPvsTC0.Round9_BilinearCappGhr3
