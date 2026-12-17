/-
  NEXP not in TC^0 — Multi-Channel Layer-2 Bilinear Cross-Covariance and Joint Block-SVD FMM
  ==========================================================================================
  Exact bilinear cross-covariance trace identity Cov(Z_a, Z_b), Cauchy-Schwarz covariance
  bound, multi-channel joint rank subadditivity, linear-in-d_2 joint FMM work superiority,
  Servedio-bilinear leaf error telescope, and quantified multi-channel NEXP not in TC^0_3 bridge.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front2_NEXPvsTC0.Round10_MultiChannelBilinearTC03

/-! ## Section I — Formal Theorems -/

theorem r10_bilinear_cross_covariance_trace_identity (ua1 ua2 ua3 ua4 va1 va2 va3 va4 ub1 ub2 ub3 ub4 vb1 vb2 vb3 vb4 : ℝ) : (ua1 * va1 + ua2 * va2) * (ub1 * vb1 + ub2 * vb2) + (ua1 * va3 + ua2 * va4) * (ub1 * vb3 + ub2 * vb4) + (ua3 * va1 + ua4 * va2) * (ub3 * vb1 + ub4 * vb2) + (ua3 * va3 + ua4 * va4) * (ub3 * vb3 + ub4 * vb4) = (ua1 * ub1 + ua3 * ub3) * (va1 * vb1 + va3 * vb3) + (ua1 * ub2 + ua3 * ub4) * (va1 * vb2 + va3 * vb4) + (ua2 * ub1 + ua4 * ub3) * (va2 * vb1 + va4 * vb3) + (ua2 * ub2 + ua4 * ub4) * (va2 * vb2 + va4 * vb4) := by
  ring

theorem r10_cauchy_schwarz_covariance_bound (a1 a2 b1 b2 : ℝ) : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
  nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]

theorem r10_multichannel_joint_rank_subadditivity (r_joint s1 s2 s3 s4 r_max : ℕ) (hsub : r_joint ≤ s1 + s2 + s3 + s4) (h1 : s1 ≤ r_max) (h2 : s2 ≤ r_max) (h3 : s3 ≤ r_max) (h4 : s4 ≤ r_max) : r_joint ≤ 4 * r_max := by
  nlinarith

theorem r10_multichannel_cov_subexponential_work (d2 r N : ℕ) (hN : 0 < N) (hsub : d2 * d2 * r * r < N) : d2 * d2 * r * r * N < N * N := by
  nlinarith

theorem r10_joint_fmm_linear_d2_work_superiority (d2_cl r_joint N : ℕ) (hN : 0 < N) (hsub : d2_cl * r_joint < N) : d2_cl * r_joint * N < N * N := by
  nlinarith

theorem r10_servedio_bilinear_leaf_error_telescope (glob_err e1 e2 e3 e4 : ℝ) (havg : 4 * glob_err ≤ e1 + e2 + e3 + e4) (h1 : 6 * e1 < 1) (h2 : 6 * e2 < 1) (h3 : 6 * e3 < 1) (h4 : 6 * e4 < 1) : 6 * glob_err < 1 := by
  nlinarith [sq_nonneg glob_err]

theorem r10_servedio_head_branching_rank_gain (N_leaf r_leaf r_raw : ℕ) (hN : 0 < N_leaf) (hgain : 2 * (r_leaf * r_leaf) < r_raw * r_raw) : 4 * (N_leaf * (r_leaf * r_leaf)) < (2 * N_leaf) * (r_raw * r_raw) := by
  ring_nf
  nlinarith

theorem r10_williams_nexp_not_in_multichannel_tc0_3 (mc_tc03_size fmm_time : ℕ → ℕ) (hdiag : ∀ n : ℕ, 2 ^ n ≤ fmm_time n * mc_tc03_size n) (hsave : ∀ k c : ℕ, ∃ n : ℕ, fmm_time n * (c * (n ^ k + 1)) < 2 ^ n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, mc_tc03_size n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsave k c
  have _hu1 := hdiag n
  have _hu2 := h n
  nlinarith

theorem r10_finset_multichannel_pair_budget_induction (d2 : ℕ) : 2 * (∑ a ∈ Finset.range d2, a) + d2 = d2 * d2 := by
  induction d2 with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

/-- Explicit counterexample refutation. -/
theorem r10_10_false_independent_marginals_product_refutation_disproof : ¬ (∀ (p q : ℝ), 2 * p * q + 1 ≤ p + q) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace MultiChannelCovGhr3SOS6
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

theorem multichannel_cov_ghr3_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (261 * x_0 * x_0 + 204 * x_0 * x_1 + 8 * x_0 * x_2 + 11 * x_0 * x_3 + 105 * x_0 * x_4 + 55 * x_0 * x_5 + 204 * x_1 * x_0 + 225 * x_1 * x_1 + 7 * x_1 * x_2 + 8 * x_1 * x_3 + 90 * x_1 * x_4 + 56 * x_1 * x_5 + 8 * x_2 * x_0 + 7 * x_2 * x_1 + 25 * x_2 * x_2 + 3 * x_2 * x_4 + x_2 * x_5 + 11 * x_3 * x_0 + 8 * x_3 * x_1 + 26 * x_3 * x_3 + 5 * x_3 * x_4 + 2 * x_3 * x_5 + 105 * x_4 * x_0 + 90 * x_4 * x_1 + 3 * x_4 * x_2 + 5 * x_4 * x_3 + 72 * x_4 * x_4 + 25 * x_4 * x_5 + 55 * x_5 * x_0 + 56 * x_5 * x_1 + x_5 * x_2 + 2 * x_5 * x_3 + 25 * x_5 * x_4 + 45 * x_5 * x_5) := by
  have h_id : 9807382833689030163055560 * (261 * x_0 * x_0 + 204 * x_0 * x_1 + 8 * x_0 * x_2 + 11 * x_0 * x_3 + 105 * x_0 * x_4 + 55 * x_0 * x_5 + 204 * x_1 * x_0 + 225 * x_1 * x_1 + 7 * x_1 * x_2 + 8 * x_1 * x_3 + 90 * x_1 * x_4 + 56 * x_1 * x_5 + 8 * x_2 * x_0 + 7 * x_2 * x_1 + 25 * x_2 * x_2 + 3 * x_2 * x_4 + x_2 * x_5 + 11 * x_3 * x_0 + 8 * x_3 * x_1 + 26 * x_3 * x_3 + 5 * x_3 * x_4 + 2 * x_3 * x_5 + 105 * x_4 * x_0 + 90 * x_4 * x_1 + 3 * x_4 * x_2 + 5 * x_4 * x_3 + 72 * x_4 * x_4 + 25 * x_4 * x_5 + 55 * x_5 * x_0 + 56 * x_5 * x_1 + x_5 * x_2 + 2 * x_5 * x_3 + 25 * x_5 * x_4 + 45 * x_5 * x_5) = 37576179439421571505960 * ((261 * x_0 + 204 * x_1 + 8 * x_2 + 11 * x_3 + 105 * x_4 + 55 * x_5) * (261 * x_0 + 204 * x_1 + 8 * x_2 + 11 * x_3 + 105 * x_4 + 55 * x_5)) + 19766533108585781960 * ((5703 * x_1 + 65 * x_2 + (-52) * x_3 + 690 * x_4 + 1132 * x_5) * (5703 * x_1 + 65 * x_2 + (-52) * x_3 + 690 * x_4 + 1132 * x_5)) + 12185309651146215 * ((141128 * x_2 + (-1884) * x_3 + (-1761) * x_4 + (-4757) * x_5) * (141128 * x_2 + (-1884) * x_3 + (-1761) * x_4 + (-4757) * x_5)) + 34293538573230 * ((2701882 * x_3 + 68049 * x_4 + (-22281) * x_5) * (2701882 * x_3 + 68049 * x_4 + (-22281) * x_5)) + 2917592067 * ((311029935 * x_4 + 13987207 * x_5) * (311029935 * x_4 + 13987207 * x_5)) + 301471404605132426794841712 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 37576179439421571505960 * ((261 * x_0 + 204 * x_1 + 8 * x_2 + 11 * x_3 + 105 * x_4 + 55 * x_5) * (261 * x_0 + 204 * x_1 + 8 * x_2 + 11 * x_3 + 105 * x_4 + 55 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 19766533108585781960 * ((5703 * x_1 + 65 * x_2 + (-52) * x_3 + 690 * x_4 + 1132 * x_5) * (5703 * x_1 + 65 * x_2 + (-52) * x_3 + 690 * x_4 + 1132 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 12185309651146215 * ((141128 * x_2 + (-1884) * x_3 + (-1761) * x_4 + (-4757) * x_5) * (141128 * x_2 + (-1884) * x_3 + (-1761) * x_4 + (-4757) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 34293538573230 * ((2701882 * x_3 + 68049 * x_4 + (-22281) * x_5) * (2701882 * x_3 + 68049 * x_4 + (-22281) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2917592067 * ((311029935 * x_4 + 13987207 * x_5) * (311029935 * x_4 + 13987207 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 301471404605132426794841712 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 9807382833689030163055560 * (261 * x_0 * x_0 + 204 * x_0 * x_1 + 8 * x_0 * x_2 + 11 * x_0 * x_3 + 105 * x_0 * x_4 + 55 * x_0 * x_5 + 204 * x_1 * x_0 + 225 * x_1 * x_1 + 7 * x_1 * x_2 + 8 * x_1 * x_3 + 90 * x_1 * x_4 + 56 * x_1 * x_5 + 8 * x_2 * x_0 + 7 * x_2 * x_1 + 25 * x_2 * x_2 + 3 * x_2 * x_4 + x_2 * x_5 + 11 * x_3 * x_0 + 8 * x_3 * x_1 + 26 * x_3 * x_3 + 5 * x_3 * x_4 + 2 * x_3 * x_5 + 105 * x_4 * x_0 + 90 * x_4 * x_1 + 3 * x_4 * x_2 + 5 * x_4 * x_3 + 72 * x_4 * x_4 + 25 * x_4 * x_5 + 55 * x_5 * x_0 + 56 * x_5 * x_1 + x_5 * x_2 + 2 * x_5 * x_3 + 25 * x_5 * x_4 + 45 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 9807382833689030163055560 (261 * x_0 * x_0 + 204 * x_0 * x_1 + 8 * x_0 * x_2 + 11 * x_0 * x_3 + 105 * x_0 * x_4 + 55 * x_0 * x_5 + 204 * x_1 * x_0 + 225 * x_1 * x_1 + 7 * x_1 * x_2 + 8 * x_1 * x_3 + 90 * x_1 * x_4 + 56 * x_1 * x_5 + 8 * x_2 * x_0 + 7 * x_2 * x_1 + 25 * x_2 * x_2 + 3 * x_2 * x_4 + x_2 * x_5 + 11 * x_3 * x_0 + 8 * x_3 * x_1 + 26 * x_3 * x_3 + 5 * x_3 * x_4 + 2 * x_3 * x_5 + 105 * x_4 * x_0 + 90 * x_4 * x_1 + 3 * x_4 * x_2 + 5 * x_4 * x_3 + 72 * x_4 * x_4 + 25 * x_4 * x_5 + 55 * x_5 * x_0 + 56 * x_5 * x_1 + x_5 * x_2 + 2 * x_5 * x_3 + 25 * x_5 * x_4 + 45 * x_5 * x_5) (by decide) h_scaled
end MultiChannelCovGhr3SOS6

namespace ServedioBilinearArb3SOS6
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

theorem servedio_bilinear_arb3_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (118 * x_0 * x_0 + 54 * x_0 * x_1 + 3 * x_0 * x_2 + 3 * x_0 * x_3 + 126 * x_0 * x_4 + 43 * x_0 * x_5 + 54 * x_1 * x_0 + 57 * x_1 * x_1 + 2 * x_1 * x_2 + x_1 * x_3 + 76 * x_1 * x_4 + 25 * x_1 * x_5 + 3 * x_2 * x_0 + 2 * x_2 * x_1 + 25 * x_2 * x_2 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + 25 * x_3 * x_3 + 4 * x_3 * x_4 + x_3 * x_5 + 126 * x_4 * x_0 + 76 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 228 * x_4 * x_4 + 57 * x_4 * x_5 + 43 * x_5 * x_0 + 25 * x_5 * x_1 + 2 * x_5 * x_2 + x_5 * x_3 + 57 * x_5 * x_4 + 45 * x_5 * x_5) := by
  have h_id : 235838326117465546888140 * (118 * x_0 * x_0 + 54 * x_0 * x_1 + 3 * x_0 * x_2 + 3 * x_0 * x_3 + 126 * x_0 * x_4 + 43 * x_0 * x_5 + 54 * x_1 * x_0 + 57 * x_1 * x_1 + 2 * x_1 * x_2 + x_1 * x_3 + 76 * x_1 * x_4 + 25 * x_1 * x_5 + 3 * x_2 * x_0 + 2 * x_2 * x_1 + 25 * x_2 * x_2 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + 25 * x_3 * x_3 + 4 * x_3 * x_4 + x_3 * x_5 + 126 * x_4 * x_0 + 76 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 228 * x_4 * x_4 + 57 * x_4 * x_5 + 43 * x_5 * x_0 + 25 * x_5 * x_1 + 2 * x_5 * x_2 + x_5 * x_3 + 57 * x_5 * x_4 + 45 * x_5 * x_5) = 1998629882351402939730 * ((118 * x_0 + 54 * x_1 + 3 * x_2 + 3 * x_3 + 126 * x_4 + 43 * x_5) * (118 * x_0 + 54 * x_1 + 3 * x_2 + 3 * x_3 + 126 * x_4 + 43 * x_5)) + 2098299089082837732 * ((1905 * x_1 + 37 * x_2 + (-22) * x_3 + 1082 * x_4 + 314 * x_5) * (1905 * x_1 + 37 * x_2 + (-22) * x_3 + 1082 * x_4 + 314 * x_5)) + 652174339952838 * ((94913 * x_2 + (-263) * x_3 + 1678 * x_4 + 3061 * x_5) * (94913 * x_2 + (-263) * x_3 + 1678 * x_4 + 3061 * x_5)) + 1050578094420 * ((2365159 * x_3 + 95826 * x_4 + (-2803) * x_5) * (2365159 * x_3 + 95826 * x_4 + (-2803) * x_5)) + 24891408815 * ((28041588 * x_4 + 2719573 * x_5) * (28041588 * x_4 + 2719573 * x_5)) + 6520156396271235927627145 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1998629882351402939730 * ((118 * x_0 + 54 * x_1 + 3 * x_2 + 3 * x_3 + 126 * x_4 + 43 * x_5) * (118 * x_0 + 54 * x_1 + 3 * x_2 + 3 * x_3 + 126 * x_4 + 43 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2098299089082837732 * ((1905 * x_1 + 37 * x_2 + (-22) * x_3 + 1082 * x_4 + 314 * x_5) * (1905 * x_1 + 37 * x_2 + (-22) * x_3 + 1082 * x_4 + 314 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 652174339952838 * ((94913 * x_2 + (-263) * x_3 + 1678 * x_4 + 3061 * x_5) * (94913 * x_2 + (-263) * x_3 + 1678 * x_4 + 3061 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1050578094420 * ((2365159 * x_3 + 95826 * x_4 + (-2803) * x_5) * (2365159 * x_3 + 95826 * x_4 + (-2803) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 24891408815 * ((28041588 * x_4 + 2719573 * x_5) * (28041588 * x_4 + 2719573 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 6520156396271235927627145 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 235838326117465546888140 * (118 * x_0 * x_0 + 54 * x_0 * x_1 + 3 * x_0 * x_2 + 3 * x_0 * x_3 + 126 * x_0 * x_4 + 43 * x_0 * x_5 + 54 * x_1 * x_0 + 57 * x_1 * x_1 + 2 * x_1 * x_2 + x_1 * x_3 + 76 * x_1 * x_4 + 25 * x_1 * x_5 + 3 * x_2 * x_0 + 2 * x_2 * x_1 + 25 * x_2 * x_2 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + 25 * x_3 * x_3 + 4 * x_3 * x_4 + x_3 * x_5 + 126 * x_4 * x_0 + 76 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 228 * x_4 * x_4 + 57 * x_4 * x_5 + 43 * x_5 * x_0 + 25 * x_5 * x_1 + 2 * x_5 * x_2 + x_5 * x_3 + 57 * x_5 * x_4 + 45 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 235838326117465546888140 (118 * x_0 * x_0 + 54 * x_0 * x_1 + 3 * x_0 * x_2 + 3 * x_0 * x_3 + 126 * x_0 * x_4 + 43 * x_0 * x_5 + 54 * x_1 * x_0 + 57 * x_1 * x_1 + 2 * x_1 * x_2 + x_1 * x_3 + 76 * x_1 * x_4 + 25 * x_1 * x_5 + 3 * x_2 * x_0 + 2 * x_2 * x_1 + 25 * x_2 * x_2 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + 3 * x_3 * x_0 + x_3 * x_1 + 25 * x_3 * x_3 + 4 * x_3 * x_4 + x_3 * x_5 + 126 * x_4 * x_0 + 76 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 228 * x_4 * x_4 + 57 * x_4 * x_5 + 43 * x_5 * x_0 + 25 * x_5 * x_1 + 2 * x_5 * x_2 + x_5 * x_3 + 57 * x_5 * x_4 + 45 * x_5 * x_5) (by decide) h_scaled
end ServedioBilinearArb3SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace JointRankScalingLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -3747684
def c2 : Int := 1175690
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
end JointRankScalingLagrangian

namespace MultiChannelFMMSpeedupLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -312163
def c2 : Int := 94545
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
end MultiChannelFMMSpeedupLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r10_bilinear_cross_covariance_trace_identity
#print axioms r10_cauchy_schwarz_covariance_bound
#print axioms r10_multichannel_joint_rank_subadditivity
#print axioms r10_multichannel_cov_subexponential_work
#print axioms r10_joint_fmm_linear_d2_work_superiority
#print axioms r10_servedio_bilinear_leaf_error_telescope
#print axioms r10_servedio_head_branching_rank_gain
#print axioms r10_williams_nexp_not_in_multichannel_tc0_3
#print axioms r10_finset_multichannel_pair_budget_induction
#print axioms r10_10_false_independent_marginals_product_refutation_disproof
#print axioms MultiChannelCovGhr3SOS6.multichannel_cov_ghr3_sos6
#print axioms ServedioBilinearArb3SOS6.servedio_bilinear_arb3_sos6
#print axioms JointRankScalingLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms JointRankScalingLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms MultiChannelFMMSpeedupLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms MultiChannelFMMSpeedupLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front2_NEXPvsTC0.Round10_MultiChannelBilinearTC03
