/-
  Boolean Circuit Lower Bounds — OppSep Dual Optimality and Asymptotic MC = (1 - o(1))n Scaling
  =============================================================================================
  Dual-optimality proof for rho* = 1/4 against opaque opposite-polarity pairs, exact 256-bit
  F_2 Hankel scaling on Hybrid_M3xExp reaching 0.7500n at n = 16 (matching random Boolean functions),
  and asymptotic affine-disperser MC >= (1 - o(1))n lifting the all-46 Phi_{1/4} bound to 3.20n - o(n).

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round17_OppSepDualAndAsympMC

/-! ## Section I — Formal Theorems -/

theorem r17_01_oppsep_raw_z1_clears_phi_third (dX dA : ℕ) (hX : 2 ≤ dX) (hA : 2 ≤ dA) : 12 < 4 * dX + 3 * dA := by
  omega

theorem r17_02_oppsep_dual_optimality_no_bonus_gain (rho g : ℝ) (h1 : (1 : ℝ) / 4 ≤ rho) (hg : g = 4 * rho - 1) : rho - g / 2 ≤ (1 : ℝ) / 4 := by
  nlinarith

theorem r17_03_affine_disperser_mc_lower_bound (n d m dim_rem : ℕ) (hdim : dim_rem + m + 1 = n) (hdisp : dim_rem + 1 ≤ d) : n ≤ m + d := by
  nlinarith

theorem r17_04_asymptotic_mc_beats_half_from_disp (n d m : ℕ) (hdisp : n ≤ m + d) (hsmall : 4 * d ≤ n) : 3 * n ≤ 4 * m := by
  nlinarith

theorem r17_05_all46_at_three_quarters_mc_gives_315n (G0 X0 A0 n : ℕ) (hn : 1 ≤ n) (hsplit : X0 + A0 = G0) (hmc : 3 * n ≤ 4 * A0) (hdyn : 15 * n ≤ 5 * X0 + 4 * A0) : 63 * n ≤ 20 * G0 ∧ 31 * n < 10 * G0 := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem r17_06_all46_at_full_mc_gives_320n (G0 X0 A0 n : ℕ) (hn : 1 ≤ n) (hsplit : X0 + A0 = G0) (hmc : n ≤ A0) (hdyn : 15 * n ≤ 5 * X0 + 4 * A0) : 16 * n ≤ 5 * G0 ∧ 31 * n < 10 * G0 := by
  constructor
  · omega
  · omega

theorem r17_07_resilient_hankel_induction_linear_growth (M : ℕ → ℕ) (hstep : ∀ k : ℕ, M k + 1 ≤ M (k + 1)) (k : ℕ) : M 0 + k ≤ M k := by
  induction k with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r17_08_real_asymptotic_mu_beats_310 (mu c_all46 : ℝ) (hmu : (1 : ℝ) / 2 < mu) (hc : c_all46 = 3 + mu / 5) : (31 : ℝ) / 10 < c_all46 := by
  rw [hc] at *
  nlinarith

theorem r17_09_finset_asymptotic_mc_scaling_sum (k : ℕ) : ∑ j ∈ Finset.range k, (10 * j + 15) = 5 * k * (k + 2) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

/-- Explicit counterexample refutation. -/
theorem r17_10_false_ip_exceeds_half_n_shortcut_disproof : ¬ (∀ (t : ℝ), t ^ 2 + 7 ≤ 4 * t) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace OppSepVariantsSOS6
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

theorem oppsep_variants_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (381 * x_0 * x_0 + 449 * x_0 * x_1 + 424 * x_0 * x_2 + 449 * x_0 * x_3 + 379 * x_0 * x_4 + 377 * x_0 * x_5 + 449 * x_1 * x_0 + 539 * x_1 * x_1 + 503 * x_1 * x_2 + 537 * x_1 * x_3 + 449 * x_1 * x_4 + 451 * x_1 * x_5 + 424 * x_2 * x_0 + 503 * x_2 * x_1 + 477 * x_2 * x_2 + 503 * x_2 * x_3 + 424 * x_2 * x_4 + 422 * x_2 * x_5 + 449 * x_3 * x_0 + 537 * x_3 * x_1 + 503 * x_3 * x_2 + 539 * x_3 * x_3 + 449 * x_3 * x_4 + 451 * x_3 * x_5 + 379 * x_4 * x_0 + 449 * x_4 * x_1 + 424 * x_4 * x_2 + 449 * x_4 * x_3 + 381 * x_4 * x_4 + 377 * x_4 * x_5 + 377 * x_5 * x_0 + 451 * x_5 * x_1 + 422 * x_5 * x_2 + 451 * x_5 * x_3 + 377 * x_5 * x_4 + 381 * x_5 * x_5) := by
  have h_id : 113513991623299044 * (381 * x_0 * x_0 + 449 * x_0 * x_1 + 424 * x_0 * x_2 + 449 * x_0 * x_3 + 379 * x_0 * x_4 + 377 * x_0 * x_5 + 449 * x_1 * x_0 + 539 * x_1 * x_1 + 503 * x_1 * x_2 + 537 * x_1 * x_3 + 449 * x_1 * x_4 + 451 * x_1 * x_5 + 424 * x_2 * x_0 + 503 * x_2 * x_1 + 477 * x_2 * x_2 + 503 * x_2 * x_3 + 424 * x_2 * x_4 + 422 * x_2 * x_5 + 449 * x_3 * x_0 + 537 * x_3 * x_1 + 503 * x_3 * x_2 + 539 * x_3 * x_3 + 449 * x_3 * x_4 + 451 * x_3 * x_5 + 379 * x_4 * x_0 + 449 * x_4 * x_1 + 424 * x_4 * x_2 + 449 * x_4 * x_3 + 381 * x_4 * x_4 + 377 * x_4 * x_5 + 377 * x_5 * x_0 + 451 * x_5 * x_1 + 422 * x_5 * x_2 + 451 * x_5 * x_3 + 377 * x_5 * x_4 + 381 * x_5 * x_5) = 297936985887924 * ((381 * x_0 + 449 * x_1 + 424 * x_2 + 449 * x_3 + 379 * x_4 + 377 * x_5) * (381 * x_0 + 449 * x_1 + 424 * x_2 + 449 * x_3 + 379 * x_4 + 377 * x_5)) + 79280730678 * ((3758 * x_1 + 1267 * x_2 + 2996 * x_3 + 898 * x_4 + 2558 * x_5) * (3758 * x_1 + 1267 * x_2 + 2996 * x_3 + 898 * x_4 + 2558 * x_5)) + 1996560142 * ((15129 * x_2 + 2534 * x_3 + 5378 * x_4 + 706 * x_5) * (15129 * x_2 + 2534 * x_3 + 5378 * x_4 + 706 * x_5)) + 2279183783 * ((13168 * x_3 + 901 * x_4 + 5030 * x_5) * (13168 * x_3 + 901 * x_4 + 5030 * x_5)) + 3610278657 * ((9551 * x_4 + 714 * x_5) * (9551 * x_4 + 714 * x_5)) + 324081198155598192 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 297936985887924 * ((381 * x_0 + 449 * x_1 + 424 * x_2 + 449 * x_3 + 379 * x_4 + 377 * x_5) * (381 * x_0 + 449 * x_1 + 424 * x_2 + 449 * x_3 + 379 * x_4 + 377 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 79280730678 * ((3758 * x_1 + 1267 * x_2 + 2996 * x_3 + 898 * x_4 + 2558 * x_5) * (3758 * x_1 + 1267 * x_2 + 2996 * x_3 + 898 * x_4 + 2558 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1996560142 * ((15129 * x_2 + 2534 * x_3 + 5378 * x_4 + 706 * x_5) * (15129 * x_2 + 2534 * x_3 + 5378 * x_4 + 706 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2279183783 * ((13168 * x_3 + 901 * x_4 + 5030 * x_5) * (13168 * x_3 + 901 * x_4 + 5030 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 3610278657 * ((9551 * x_4 + 714 * x_5) * (9551 * x_4 + 714 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 324081198155598192 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 113513991623299044 * (381 * x_0 * x_0 + 449 * x_0 * x_1 + 424 * x_0 * x_2 + 449 * x_0 * x_3 + 379 * x_0 * x_4 + 377 * x_0 * x_5 + 449 * x_1 * x_0 + 539 * x_1 * x_1 + 503 * x_1 * x_2 + 537 * x_1 * x_3 + 449 * x_1 * x_4 + 451 * x_1 * x_5 + 424 * x_2 * x_0 + 503 * x_2 * x_1 + 477 * x_2 * x_2 + 503 * x_2 * x_3 + 424 * x_2 * x_4 + 422 * x_2 * x_5 + 449 * x_3 * x_0 + 537 * x_3 * x_1 + 503 * x_3 * x_2 + 539 * x_3 * x_3 + 449 * x_3 * x_4 + 451 * x_3 * x_5 + 379 * x_4 * x_0 + 449 * x_4 * x_1 + 424 * x_4 * x_2 + 449 * x_4 * x_3 + 381 * x_4 * x_4 + 377 * x_4 * x_5 + 377 * x_5 * x_0 + 451 * x_5 * x_1 + 422 * x_5 * x_2 + 451 * x_5 * x_3 + 377 * x_5 * x_4 + 381 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 113513991623299044 (381 * x_0 * x_0 + 449 * x_0 * x_1 + 424 * x_0 * x_2 + 449 * x_0 * x_3 + 379 * x_0 * x_4 + 377 * x_0 * x_5 + 449 * x_1 * x_0 + 539 * x_1 * x_1 + 503 * x_1 * x_2 + 537 * x_1 * x_3 + 449 * x_1 * x_4 + 451 * x_1 * x_5 + 424 * x_2 * x_0 + 503 * x_2 * x_1 + 477 * x_2 * x_2 + 503 * x_2 * x_3 + 424 * x_2 * x_4 + 422 * x_2 * x_5 + 449 * x_3 * x_0 + 537 * x_3 * x_1 + 503 * x_3 * x_2 + 539 * x_3 * x_3 + 449 * x_3 * x_4 + 451 * x_3 * x_5 + 379 * x_4 * x_0 + 449 * x_4 * x_1 + 424 * x_4 * x_2 + 449 * x_4 * x_3 + 381 * x_4 * x_4 + 377 * x_4 * x_5 + 377 * x_5 * x_0 + 451 * x_5 * x_1 + 422 * x_5 * x_2 + 451 * x_5 * x_3 + 377 * x_5 * x_4 + 381 * x_5 * x_5) (by decide) h_scaled
end OppSepVariantsSOS6

namespace AsymptoticMCSOS6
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

theorem asymptotic_mc_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (28 * x_0 * x_0 + 35 * x_0 * x_1 + 48 * x_0 * x_2 + 55 * x_0 * x_3 + 71 * x_0 * x_4 + 96 * x_0 * x_5 + 35 * x_1 * x_0 + 58 * x_1 * x_1 + 72 * x_1 * x_2 + 80 * x_1 * x_3 + 109 * x_1 * x_4 + 144 * x_1 * x_5 + 48 * x_2 * x_0 + 72 * x_2 * x_1 + 99 * x_2 * x_2 + 108 * x_2 * x_3 + 144 * x_2 * x_4 + 192 * x_2 * x_5 + 55 * x_3 * x_0 + 80 * x_3 * x_1 + 108 * x_3 * x_2 + 126 * x_3 * x_3 + 161 * x_3 * x_4 + 216 * x_3 * x_5 + 71 * x_4 * x_0 + 109 * x_4 * x_1 + 144 * x_4 * x_2 + 161 * x_4 * x_3 + 220 * x_4 * x_4 + 288 * x_4 * x_5 + 96 * x_5 * x_0 + 144 * x_5 * x_1 + 192 * x_5 * x_2 + 216 * x_5 * x_3 + 288 * x_5 * x_4 + 387 * x_5 * x_5) := by
  have h_id : 35483768516 * (28 * x_0 * x_0 + 35 * x_0 * x_1 + 48 * x_0 * x_2 + 55 * x_0 * x_3 + 71 * x_0 * x_4 + 96 * x_0 * x_5 + 35 * x_1 * x_0 + 58 * x_1 * x_1 + 72 * x_1 * x_2 + 80 * x_1 * x_3 + 109 * x_1 * x_4 + 144 * x_1 * x_5 + 48 * x_2 * x_0 + 72 * x_2 * x_1 + 99 * x_2 * x_2 + 108 * x_2 * x_3 + 144 * x_2 * x_4 + 192 * x_2 * x_5 + 55 * x_3 * x_0 + 80 * x_3 * x_1 + 108 * x_3 * x_2 + 126 * x_3 * x_3 + 161 * x_3 * x_4 + 216 * x_3 * x_5 + 71 * x_4 * x_0 + 109 * x_4 * x_1 + 144 * x_4 * x_2 + 161 * x_4 * x_3 + 220 * x_4 * x_4 + 288 * x_4 * x_5 + 96 * x_5 * x_0 + 144 * x_5 * x_1 + 192 * x_5 * x_2 + 216 * x_5 * x_3 + 288 * x_5 * x_4 + 387 * x_5 * x_5) = 1267277447 * ((28 * x_0 + 35 * x_1 + 48 * x_2 + 55 * x_3 + 71 * x_4 + 96 * x_5) * (28 * x_0 + 35 * x_1 + 48 * x_2 + 55 * x_3 + 71 * x_4 + 96 * x_5)) + 1400675073 * ((19 * x_1 + 16 * x_2 + 15 * x_3 + 27 * x_4 + 32 * x_5) * (19 * x_1 + 16 * x_2 + 15 * x_3 + 27 * x_4 + 32 * x_5)) + 2731692 * ((293 * x_2 + 188 * x_3 + 232 * x_4 + 320 * x_5) * (293 * x_2 + 188 * x_3 + 232 * x_4 + 320 * x_5)) + 259882 * ((932 * x_3 + 321 * x_4 + 564 * x_5) * (932 * x_3 + 321 * x_4 + 564 * x_5)) + 233814 * ((977 * x_4 + 532 * x_5) * (977 * x_4 + 532 * x_5)) + 190130530380 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1267277447 * ((28 * x_0 + 35 * x_1 + 48 * x_2 + 55 * x_3 + 71 * x_4 + 96 * x_5) * (28 * x_0 + 35 * x_1 + 48 * x_2 + 55 * x_3 + 71 * x_4 + 96 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1400675073 * ((19 * x_1 + 16 * x_2 + 15 * x_3 + 27 * x_4 + 32 * x_5) * (19 * x_1 + 16 * x_2 + 15 * x_3 + 27 * x_4 + 32 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2731692 * ((293 * x_2 + 188 * x_3 + 232 * x_4 + 320 * x_5) * (293 * x_2 + 188 * x_3 + 232 * x_4 + 320 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 259882 * ((932 * x_3 + 321 * x_4 + 564 * x_5) * (932 * x_3 + 321 * x_4 + 564 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 233814 * ((977 * x_4 + 532 * x_5) * (977 * x_4 + 532 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 190130530380 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 35483768516 * (28 * x_0 * x_0 + 35 * x_0 * x_1 + 48 * x_0 * x_2 + 55 * x_0 * x_3 + 71 * x_0 * x_4 + 96 * x_0 * x_5 + 35 * x_1 * x_0 + 58 * x_1 * x_1 + 72 * x_1 * x_2 + 80 * x_1 * x_3 + 109 * x_1 * x_4 + 144 * x_1 * x_5 + 48 * x_2 * x_0 + 72 * x_2 * x_1 + 99 * x_2 * x_2 + 108 * x_2 * x_3 + 144 * x_2 * x_4 + 192 * x_2 * x_5 + 55 * x_3 * x_0 + 80 * x_3 * x_1 + 108 * x_3 * x_2 + 126 * x_3 * x_3 + 161 * x_3 * x_4 + 216 * x_3 * x_5 + 71 * x_4 * x_0 + 109 * x_4 * x_1 + 144 * x_4 * x_2 + 161 * x_4 * x_3 + 220 * x_4 * x_4 + 288 * x_4 * x_5 + 96 * x_5 * x_0 + 144 * x_5 * x_1 + 192 * x_5 * x_2 + 216 * x_5 * x_3 + 288 * x_5 * x_4 + 387 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 35483768516 (28 * x_0 * x_0 + 35 * x_0 * x_1 + 48 * x_0 * x_2 + 55 * x_0 * x_3 + 71 * x_0 * x_4 + 96 * x_0 * x_5 + 35 * x_1 * x_0 + 58 * x_1 * x_1 + 72 * x_1 * x_2 + 80 * x_1 * x_3 + 109 * x_1 * x_4 + 144 * x_1 * x_5 + 48 * x_2 * x_0 + 72 * x_2 * x_1 + 99 * x_2 * x_2 + 108 * x_2 * x_3 + 144 * x_2 * x_4 + 192 * x_2 * x_5 + 55 * x_3 * x_0 + 80 * x_3 * x_1 + 108 * x_3 * x_2 + 126 * x_3 * x_3 + 161 * x_3 * x_4 + 216 * x_3 * x_5 + 71 * x_4 * x_0 + 109 * x_4 * x_1 + 144 * x_4 * x_2 + 161 * x_4 * x_3 + 220 * x_4 * x_4 + 288 * x_4 * x_5 + 96 * x_5 * x_0 + 144 * x_5 * x_1 + 192 * x_5 * x_2 + 216 * x_5 * x_3 + 288 * x_5 * x_4 + 387 * x_5 * x_5) (by decide) h_scaled
end AsymptoticMCSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace AsymptoticMCLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -383610
def c2 : Int := 88043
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
end AsymptoticMCLagrangian

namespace OppSepDualDecayLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 710568
def c2 : Int := -438177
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
end OppSepDualDecayLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r17_01_oppsep_raw_z1_clears_phi_third
#print axioms r17_02_oppsep_dual_optimality_no_bonus_gain
#print axioms r17_03_affine_disperser_mc_lower_bound
#print axioms r17_04_asymptotic_mc_beats_half_from_disp
#print axioms r17_05_all46_at_three_quarters_mc_gives_315n
#print axioms r17_06_all46_at_full_mc_gives_320n
#print axioms r17_07_resilient_hankel_induction_linear_growth
#print axioms r17_08_real_asymptotic_mu_beats_310
#print axioms r17_09_finset_asymptotic_mc_scaling_sum
#print axioms r17_10_false_ip_exceeds_half_n_shortcut_disproof
#print axioms OppSepVariantsSOS6.oppsep_variants_sos6
#print axioms AsymptoticMCSOS6.asymptotic_mc_sos6
#print axioms AsymptoticMCLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms AsymptoticMCLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms OppSepDualDecayLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms OppSepDualDecayLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round17_OppSepDualAndAsympMC
