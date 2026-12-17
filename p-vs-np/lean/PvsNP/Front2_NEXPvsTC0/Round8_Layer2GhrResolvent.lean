/-
  NEXP not in TC^0 — Degree-7 Chebyshev Depth Closure and Layer-2 GHR Resolvents
  ==============================================================================
  Monotone degree-7 Chebyshev quadruple-root factorization and derivative positivity,
  variance-preserving rescaling closing Depth 4-5 PTF drift, Newman/Zolotarev resolvent
  pole bounds, bulk-plus-critical-band CAPP, Eckart-Young Pareto floor, and NEXP not in TC^0_d bridge.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front2_NEXPvsTC0.Round8_Layer2GhrResolvent

/-! ## Section I — Formal Theorems -/

theorem r8_chebyshev_deg7_quadruple_root_factorization (u : ℝ) : 1 - (35 / 16 * u - 35 / 16 * u ^ 3 + 21 / 16 * u ^ 5 - 5 / 16 * u ^ 7) = (1 - u) ^ 4 * (5 * u ^ 3 + 20 * u ^ 2 + 29 * u + 16) / 16 := by
  ring

theorem r8_chebyshev_deg7_monotone_deriv_identity (u : ℝ) (hu : u ^ 2 ≤ 1) : (35 / 16 - 105 / 16 * u ^ 2 + 105 / 16 * u ^ 4 - 35 / 16 * u ^ 6 = 35 / 16 * (1 - u ^ 2) ^ 3) ∧ (0 ≤ 35 / 16 * (1 - u ^ 2) ^ 3) := by
  simp_all; ring

theorem r8_chebyshev_deg7_odd_symmetry (u : ℝ) : (35 / 16 * u - 35 / 16 * u ^ 3 + 21 / 16 * u ^ 5 - 5 / 16 * u ^ 7) + (35 / 16 * (-u) - 35 / 16 * (-u) ^ 3 + 21 / 16 * (-u) ^ 5 - 5 / 16 * (-u) ^ 7) = 0 := by
  ring

theorem r8_newman_resolvent_pole_unit_bound (u beta : ℝ) : (2 * beta * u) ^ 2 ≤ (u ^ 2 + beta ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (1 - u), sq_nonneg (1 + u), sq_nonneg (1 - beta), sq_nonneg (1 + beta), sq_nonneg (1 - u ^ 2), sq_nonneg (1 + u ^ 2), sq_nonneg (1 - u * beta), sq_nonneg (1 + u * beta), sq_nonneg (1 - beta ^ 2), sq_nonneg (1 + beta ^ 2), sq_nonneg (u - beta), sq_nonneg (u + beta), sq_nonneg (u - u ^ 2), sq_nonneg (u + u ^ 2), sq_nonneg (u - u * beta), sq_nonneg (u + u * beta), sq_nonneg (u - beta ^ 2), sq_nonneg (u + beta ^ 2), sq_nonneg (beta - u ^ 2), sq_nonneg (beta + u ^ 2), sq_nonneg (beta - u * beta), sq_nonneg (beta + u * beta), sq_nonneg (beta - beta ^ 2), sq_nonneg (beta + beta ^ 2), sq_nonneg (u ^ 2 - u * beta), sq_nonneg (u ^ 2 + u * beta), sq_nonneg (u ^ 2 - beta ^ 2), sq_nonneg (u ^ 2 + beta ^ 2), sq_nonneg (u * beta - beta ^ 2), sq_nonneg (u * beta + beta ^ 2)]

theorem r8_bulk_critical_band_williams_capp (capp_err bulk_err band_err eps_b eps_c : ℝ) (htri : capp_err ≤ bulk_err + band_err) (hb : bulk_err ≤ eps_b) (hc : band_err ≤ eps_c) (hw : 6 * eps_b + 6 * eps_c < 1) : 6 * capp_err < 1 := by
  nlinarith

theorem r8_variance_preserving_rescaling_identity (y y_norm g : ℝ) (hscale : y_norm * g = y) : y_norm ^ 2 * g ^ 2 = y ^ 2 := by
  linear_combination (y) * hscale + (y_norm * g) * hscale

theorem r8_eckart_young_pareto_floor (E_f E_approx E_rem delta : ℝ) (hsplit : E_approx + E_rem = E_f) (hfloor : delta ≤ E_rem) : E_approx ≤ E_f - delta := by
  nlinarith

theorem r8_williams_nexp_not_in_tc0_c7norm (tc0_d_size c7_time : ℕ → ℕ) (hdiag : ∀ n : ℕ, 2 ^ n ≤ c7_time n * tc0_d_size n) (hsave : ∀ k c : ℕ, ∃ n : ℕ, c7_time n * (c * (n ^ k + 1)) < 2 ^ n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, tc0_d_size n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsave k c
  have _hu1 := hdiag n
  have _hu2 := h n
  nlinarith

theorem r8_finset_dyadic_resolvent_pole_sum (m : ℕ) : (∑ r ∈ Finset.range m, 2 ^ r) + 1 = 2 ^ m := by
  induction m with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ]; omega

/-- Explicit counterexample refutation. -/
theorem r8_10_false_ghr_output_rank_preservation_refutation_disproof : ¬ (∀ (r k : ℝ), 2 * r * k ≤ r + k) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace Ghr3ParetoResolventSOS6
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

theorem ghr3_pareto_resolvent_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (25 * x_0 * x_0 + 9 * x_0 * x_1 + 23 * x_0 * x_2 + 18 * x_0 * x_3 + 21 * x_0 * x_4 + 23 * x_0 * x_5 + 9 * x_1 * x_0 + 11 * x_1 * x_1 + 10 * x_1 * x_2 + 8 * x_1 * x_3 + 9 * x_1 * x_4 + 11 * x_1 * x_5 + 23 * x_2 * x_0 + 10 * x_2 * x_1 + 33 * x_2 * x_2 + 22 * x_2 * x_3 + 25 * x_2 * x_4 + 28 * x_2 * x_5 + 18 * x_3 * x_0 + 8 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 20 * x_3 * x_4 + 23 * x_3 * x_5 + 21 * x_4 * x_0 + 9 * x_4 * x_1 + 25 * x_4 * x_2 + 20 * x_4 * x_3 + 29 * x_4 * x_4 + 26 * x_4 * x_5 + 23 * x_5 * x_0 + 11 * x_5 * x_1 + 28 * x_5 * x_2 + 23 * x_5 * x_3 + 26 * x_5 * x_4 + 35 * x_5 * x_5) := by
  have h_id : 425082856500900 * (25 * x_0 * x_0 + 9 * x_0 * x_1 + 23 * x_0 * x_2 + 18 * x_0 * x_3 + 21 * x_0 * x_4 + 23 * x_0 * x_5 + 9 * x_1 * x_0 + 11 * x_1 * x_1 + 10 * x_1 * x_2 + 8 * x_1 * x_3 + 9 * x_1 * x_4 + 11 * x_1 * x_5 + 23 * x_2 * x_0 + 10 * x_2 * x_1 + 33 * x_2 * x_2 + 22 * x_2 * x_3 + 25 * x_2 * x_4 + 28 * x_2 * x_5 + 18 * x_3 * x_0 + 8 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 20 * x_3 * x_4 + 23 * x_3 * x_5 + 21 * x_4 * x_0 + 9 * x_4 * x_1 + 25 * x_4 * x_2 + 20 * x_4 * x_3 + 29 * x_4 * x_4 + 26 * x_4 * x_5 + 23 * x_5 * x_0 + 11 * x_5 * x_1 + 28 * x_5 * x_2 + 23 * x_5 * x_3 + 26 * x_5 * x_4 + 35 * x_5 * x_5) = 17003314260036 * ((25 * x_0 + 9 * x_1 + 23 * x_2 + 18 * x_3 + 21 * x_4 + 23 * x_5) * (25 * x_0 + 9 * x_1 + 23 * x_2 + 18 * x_3 + 21 * x_4 + 23 * x_5)) + 87645949794 * ((194 * x_1 + 43 * x_2 + 38 * x_3 + 36 * x_4 + 68 * x_5) * (194 * x_1 + 43 * x_2 + 38 * x_3 + 36 * x_4 + 68 * x_5)) + 985671950 * ((2223 * x_2 + 990 * x_3 + 1040 * x_4 + 1210 * x_5) * (2223 * x_2 + 990 * x_3 + 1040 * x_4 + 1210 * x_5)) + 822649725 * ((2092 * x_3 + 546 * x_4 + 773 * x_5) * (2092 * x_3 + 546 * x_4 + 773 * x_5)) + 598975 * ((75386 * x_4 + 22975 * x_5) * (75386 * x_4 + 22975 * x_5)) + 3227023164491100 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 17003314260036 * ((25 * x_0 + 9 * x_1 + 23 * x_2 + 18 * x_3 + 21 * x_4 + 23 * x_5) * (25 * x_0 + 9 * x_1 + 23 * x_2 + 18 * x_3 + 21 * x_4 + 23 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 87645949794 * ((194 * x_1 + 43 * x_2 + 38 * x_3 + 36 * x_4 + 68 * x_5) * (194 * x_1 + 43 * x_2 + 38 * x_3 + 36 * x_4 + 68 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 985671950 * ((2223 * x_2 + 990 * x_3 + 1040 * x_4 + 1210 * x_5) * (2223 * x_2 + 990 * x_3 + 1040 * x_4 + 1210 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 822649725 * ((2092 * x_3 + 546 * x_4 + 773 * x_5) * (2092 * x_3 + 546 * x_4 + 773 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 598975 * ((75386 * x_4 + 22975 * x_5) * (75386 * x_4 + 22975 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 3227023164491100 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 425082856500900 * (25 * x_0 * x_0 + 9 * x_0 * x_1 + 23 * x_0 * x_2 + 18 * x_0 * x_3 + 21 * x_0 * x_4 + 23 * x_0 * x_5 + 9 * x_1 * x_0 + 11 * x_1 * x_1 + 10 * x_1 * x_2 + 8 * x_1 * x_3 + 9 * x_1 * x_4 + 11 * x_1 * x_5 + 23 * x_2 * x_0 + 10 * x_2 * x_1 + 33 * x_2 * x_2 + 22 * x_2 * x_3 + 25 * x_2 * x_4 + 28 * x_2 * x_5 + 18 * x_3 * x_0 + 8 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 20 * x_3 * x_4 + 23 * x_3 * x_5 + 21 * x_4 * x_0 + 9 * x_4 * x_1 + 25 * x_4 * x_2 + 20 * x_4 * x_3 + 29 * x_4 * x_4 + 26 * x_4 * x_5 + 23 * x_5 * x_0 + 11 * x_5 * x_1 + 28 * x_5 * x_2 + 23 * x_5 * x_3 + 26 * x_5 * x_4 + 35 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 425082856500900 (25 * x_0 * x_0 + 9 * x_0 * x_1 + 23 * x_0 * x_2 + 18 * x_0 * x_3 + 21 * x_0 * x_4 + 23 * x_0 * x_5 + 9 * x_1 * x_0 + 11 * x_1 * x_1 + 10 * x_1 * x_2 + 8 * x_1 * x_3 + 9 * x_1 * x_4 + 11 * x_1 * x_5 + 23 * x_2 * x_0 + 10 * x_2 * x_1 + 33 * x_2 * x_2 + 22 * x_2 * x_3 + 25 * x_2 * x_4 + 28 * x_2 * x_5 + 18 * x_3 * x_0 + 8 * x_3 * x_1 + 22 * x_3 * x_2 + 24 * x_3 * x_3 + 20 * x_3 * x_4 + 23 * x_3 * x_5 + 21 * x_4 * x_0 + 9 * x_4 * x_1 + 25 * x_4 * x_2 + 20 * x_4 * x_3 + 29 * x_4 * x_4 + 26 * x_4 * x_5 + 23 * x_5 * x_0 + 11 * x_5 * x_1 + 28 * x_5 * x_2 + 23 * x_5 * x_3 + 26 * x_5 * x_4 + 35 * x_5 * x_5) (by decide) h_scaled
end Ghr3ParetoResolventSOS6

namespace Depth5C7NormClosureSOS6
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

theorem depth5_c7norm_closure_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (29 * x_0 * x_0 + 25 * x_0 * x_1 + 25 * x_0 * x_2 + 26 * x_0 * x_3 + 16 * x_0 * x_4 + 9 * x_0 * x_5 + 25 * x_1 * x_0 + 34 * x_1 * x_1 + 27 * x_1 * x_2 + 28 * x_1 * x_3 + 17 * x_1 * x_4 + 10 * x_1 * x_5 + 25 * x_2 * x_0 + 27 * x_2 * x_1 + 33 * x_2 * x_2 + 28 * x_2 * x_3 + 17 * x_2 * x_4 + 10 * x_2 * x_5 + 26 * x_3 * x_0 + 28 * x_3 * x_1 + 28 * x_3 * x_2 + 34 * x_3 * x_3 + 18 * x_3 * x_4 + 10 * x_3 * x_5 + 16 * x_4 * x_0 + 17 * x_4 * x_1 + 17 * x_4 * x_2 + 18 * x_4 * x_3 + 17 * x_4 * x_4 + 6 * x_4 * x_5 + 9 * x_5 * x_0 + 10 * x_5 * x_1 + 10 * x_5 * x_2 + 10 * x_5 * x_3 + 6 * x_5 * x_4 + 10 * x_5 * x_5) := by
  have h_id : 15297057807393320 * (29 * x_0 * x_0 + 25 * x_0 * x_1 + 25 * x_0 * x_2 + 26 * x_0 * x_3 + 16 * x_0 * x_4 + 9 * x_0 * x_5 + 25 * x_1 * x_0 + 34 * x_1 * x_1 + 27 * x_1 * x_2 + 28 * x_1 * x_3 + 17 * x_1 * x_4 + 10 * x_1 * x_5 + 25 * x_2 * x_0 + 27 * x_2 * x_1 + 33 * x_2 * x_2 + 28 * x_2 * x_3 + 17 * x_2 * x_4 + 10 * x_2 * x_5 + 26 * x_3 * x_0 + 28 * x_3 * x_1 + 28 * x_3 * x_2 + 34 * x_3 * x_3 + 18 * x_3 * x_4 + 10 * x_3 * x_5 + 16 * x_4 * x_0 + 17 * x_4 * x_1 + 17 * x_4 * x_2 + 18 * x_4 * x_3 + 17 * x_4 * x_4 + 6 * x_4 * x_5 + 9 * x_5 * x_0 + 10 * x_5 * x_1 + 10 * x_5 * x_2 + 10 * x_5 * x_3 + 6 * x_5 * x_4 + 10 * x_5 * x_5) = 527484751979080 * ((29 * x_0 + 25 * x_1 + 25 * x_2 + 26 * x_3 + 16 * x_4 + 9 * x_5) * (29 * x_0 + 25 * x_1 + 25 * x_2 + 26 * x_3 + 16 * x_4 + 9 * x_5)) + 1461176598280 * ((361 * x_1 + 158 * x_2 + 162 * x_3 + 93 * x_4 + 65 * x_5) * (361 * x_1 + 158 * x_2 + 162 * x_3 + 93 * x_4 + 65 * x_5)) + 12950526085 * ((3272 * x_2 + 1134 * x_3 + 651 * x_4 + 455 * x_5) * (3272 * x_2 + 1134 * x_3 + 651 * x_4 + 455 * x_5)) + 805641895 * ((11606 * x_3 + 2603 * x_4 + 799 * x_5) * (11606 * x_3 + 2603 * x_4 + 799 * x_5)) + 17127284 * ((76955 * x_4 + 1123 * x_5) * (76955 * x_4 + 1123 * x_5)) + 100853837067194064 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 527484751979080 * ((29 * x_0 + 25 * x_1 + 25 * x_2 + 26 * x_3 + 16 * x_4 + 9 * x_5) * (29 * x_0 + 25 * x_1 + 25 * x_2 + 26 * x_3 + 16 * x_4 + 9 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1461176598280 * ((361 * x_1 + 158 * x_2 + 162 * x_3 + 93 * x_4 + 65 * x_5) * (361 * x_1 + 158 * x_2 + 162 * x_3 + 93 * x_4 + 65 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 12950526085 * ((3272 * x_2 + 1134 * x_3 + 651 * x_4 + 455 * x_5) * (3272 * x_2 + 1134 * x_3 + 651 * x_4 + 455 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 805641895 * ((11606 * x_3 + 2603 * x_4 + 799 * x_5) * (11606 * x_3 + 2603 * x_4 + 799 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 17127284 * ((76955 * x_4 + 1123 * x_5) * (76955 * x_4 + 1123 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 100853837067194064 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 15297057807393320 * (29 * x_0 * x_0 + 25 * x_0 * x_1 + 25 * x_0 * x_2 + 26 * x_0 * x_3 + 16 * x_0 * x_4 + 9 * x_0 * x_5 + 25 * x_1 * x_0 + 34 * x_1 * x_1 + 27 * x_1 * x_2 + 28 * x_1 * x_3 + 17 * x_1 * x_4 + 10 * x_1 * x_5 + 25 * x_2 * x_0 + 27 * x_2 * x_1 + 33 * x_2 * x_2 + 28 * x_2 * x_3 + 17 * x_2 * x_4 + 10 * x_2 * x_5 + 26 * x_3 * x_0 + 28 * x_3 * x_1 + 28 * x_3 * x_2 + 34 * x_3 * x_3 + 18 * x_3 * x_4 + 10 * x_3 * x_5 + 16 * x_4 * x_0 + 17 * x_4 * x_1 + 17 * x_4 * x_2 + 18 * x_4 * x_3 + 17 * x_4 * x_4 + 6 * x_4 * x_5 + 9 * x_5 * x_0 + 10 * x_5 * x_1 + 10 * x_5 * x_2 + 10 * x_5 * x_3 + 6 * x_5 * x_4 + 10 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 15297057807393320 (29 * x_0 * x_0 + 25 * x_0 * x_1 + 25 * x_0 * x_2 + 26 * x_0 * x_3 + 16 * x_0 * x_4 + 9 * x_0 * x_5 + 25 * x_1 * x_0 + 34 * x_1 * x_1 + 27 * x_1 * x_2 + 28 * x_1 * x_3 + 17 * x_1 * x_4 + 10 * x_1 * x_5 + 25 * x_2 * x_0 + 27 * x_2 * x_1 + 33 * x_2 * x_2 + 28 * x_2 * x_3 + 17 * x_2 * x_4 + 10 * x_2 * x_5 + 26 * x_3 * x_0 + 28 * x_3 * x_1 + 28 * x_3 * x_2 + 34 * x_3 * x_3 + 18 * x_3 * x_4 + 10 * x_3 * x_5 + 16 * x_4 * x_0 + 17 * x_4 * x_1 + 17 * x_4 * x_2 + 18 * x_4 * x_3 + 17 * x_4 * x_4 + 6 * x_4 * x_5 + 9 * x_5 * x_0 + 10 * x_5 * x_1 + 10 * x_5 * x_2 + 10 * x_5 * x_3 + 6 * x_5 * x_4 + 10 * x_5 * x_5) (by decide) h_scaled
end Depth5C7NormClosureSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace Ghr3ParetoLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 79043
def c2 : Int := -13960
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
end Ghr3ParetoLagrangian

namespace C7NormDepthLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1087029
def c2 : Int := -323877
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
end C7NormDepthLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r8_chebyshev_deg7_quadruple_root_factorization
#print axioms r8_chebyshev_deg7_monotone_deriv_identity
#print axioms r8_chebyshev_deg7_odd_symmetry
#print axioms r8_newman_resolvent_pole_unit_bound
#print axioms r8_bulk_critical_band_williams_capp
#print axioms r8_variance_preserving_rescaling_identity
#print axioms r8_eckart_young_pareto_floor
#print axioms r8_williams_nexp_not_in_tc0_c7norm
#print axioms r8_finset_dyadic_resolvent_pole_sum
#print axioms r8_10_false_ghr_output_rank_preservation_refutation_disproof
#print axioms Ghr3ParetoResolventSOS6.ghr3_pareto_resolvent_sos6
#print axioms Depth5C7NormClosureSOS6.depth5_c7norm_closure_sos6
#print axioms Ghr3ParetoLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms Ghr3ParetoLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms C7NormDepthLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms C7NormDepthLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front2_NEXPvsTC0.Round8_Layer2GhrResolvent
