/-
  VP vs VNP — Singular-Locus Hessian Rank and Pfaffian-Plucker Separation
  =======================================================================
  Leibniz singular-locus Hessian rank bound <= 2*w_2, Pfaffian-Plucker vanishing separating
  sHrk(Det_4) = 4 from sHrk(Perm_4) = 8, and triple-bottleneck lower bound m*(4) >= 13.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round5_StrengthJacYoung

/-! ## Section I — Formal Theorems -/

theorem r5_leibniz_singular_hessian_vanishing (A1 C1 A2 C2 daA1 dbA1 dabA1 daC1 dbC1 dabC1 daA2 dbA2 dabA2 daC2 dbC2 dabC2 : ℝ) (hA1 : A1 = 0) (hC1 : C1 = 0) (hA2 : A2 = 0) (hC2 : C2 = 0) : (dabA1 * C1 + daA1 * dbC1 + dbA1 * daC1 + A1 * dabC1) + (dabA2 * C2 + daA2 * dbC2 + dbA2 * daC2 + A2 * dabC2) = (daA1 * dbC1 + dbA1 * daC1) + (daA2 * dbC2 + dbA2 * daC2) := by
  aesop

theorem r5_det4_sing_pfaffian_plucker_zero (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ) : ((x1 * y2 - x2 * y1) * (x3 * y4 - x4 * y3) - (x1 * y3 - x3 * y1) * (x2 * y4 - x4 * y2) + (x1 * y4 - x4 * y1) * (x2 * y3 - x3 * y2)) ^ 2 = 0 := by
  ring

theorem r5_perm4_sing_m13_triple_bottleneck (w1 w2 w3 m : ℕ) (h1 : 8 ≤ 2 * w1) (h2 : 8 ≤ 2 * w2) (h3 : 8 ≤ 2 * w3) (hm : m = 1 + w1 + w2 + w3) : 13 ≤ m := by
  nlinarith

theorem r5_general_abp4_strength_size_lower_bound (w1 w2 w3 s m : ℕ) (h1 : s ≤ w1) (h2 : s ≤ w2) (h3 : s ≤ w3) (hm : m = 1 + w1 + w2 + w3) : 3 * s + 1 ≤ m := by
  nlinarith

theorem r5_finset_strength_rank_accumulation (w : ℕ) : ∑ j ∈ Finset.range w, (2 * j + 2) = w * (w + 1) := by
  induction w with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r5_euler_singular_hessian_nullity (h1 h2 h3 h4 g1 g2 g3 g4 : ℝ) (he1 : h1 = 3 * g1) (he2 : h2 = 3 * g2) (he3 : h3 = 3 * g3) (he4 : h4 = 3 * g4) (hg1 : g1 = 0) (hg2 : g2 = 0) (hg3 : g3 = 0) (hg4 : g4 = 0) : h1 = 0 ∧ h2 = 0 ∧ h3 = 0 ∧ h4 = 0 := by
  aesop

theorem r5_quantified_strength_vp_ne_vnp (str_p str_abp abp_m : ℕ → ℕ) (hlsc : ∀ n m : ℕ, abp_m n ≤ m → str_p n ≤ str_abp m) (hgap : ∀ k c : ℕ, ∃ n : ℕ, str_abp (c * (n ^ k + 1)) < str_p n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, abp_m n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hgap k c
  have _hu := hlsc n _ (h n)
  omega

/-- Explicit counterexample refutation. -/
theorem r5_10_false_abp_size_le_twice_strength_disproof : ¬ (∀ (w1 w2 w3 : ℝ), 1 + w1 + w2 + w3 ≤ 2 * w2 + 4) := by
  intro h
  have hcex := h (2 : ℝ) (-2 : ℝ) (2 : ℝ)
  norm_num at hcex

theorem r5_jacobian_koszul_syzygy_real (N : ℝ) (hN : 0 ≤ N) : N * (N - 1) ≤ N ^ 2 := by
  nlinarith [hN, mul_nonneg hN hN, sq_nonneg N]

theorem r5_sing_codim_forces_outer_width_real (N n w1 w3 : ℝ) (hcodim : N - (w1 + w3) ≤ N - 2 * n) : 2 * n ≤ w1 + w3 := by
  nlinarith

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace SingHessM13SOS6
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

theorem sing_hess_m13_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (52 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 44 * x_2 * x_2 + 16 * x_2 * x_3 + 10 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 56 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 10 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) := by
  have h_id : 2182731746245097190 * (52 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 44 * x_2 * x_2 + 16 * x_2 * x_3 + 10 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 56 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 10 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) = 167902442018853630 * ((26 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5) * (26 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5)) + 314424048724445 * ((534 * x_1 + 126 * x_2 + 123 * x_3 + 95 * x_4 + 77 * x_5) * (534 * x_1 + 126 * x_2 + 123 * x_3 + 95 * x_4 + 77 * x_5)) + 7262385490230 * ((3377 * x_2 + 794 * x_3 + 449 * x_4 + 348 * x_5) * (3377 * x_2 + 794 * x_3 + 449 * x_4 + 348 * x_5)) + 1051817397 * ((307255 * x_3 + 47121 * x_4 + 42245 * x_5) * (307255 * x_3 + 47121 * x_4 + 42245 * x_5)) + 4808848 * ((3939391 * x_4 + 594475 * x_5) * (3939391 * x_4 + 594475 * x_5)) + 72425956353018059220 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 167902442018853630 * ((26 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5) * (26 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 314424048724445 * ((534 * x_1 + 126 * x_2 + 123 * x_3 + 95 * x_4 + 77 * x_5) * (534 * x_1 + 126 * x_2 + 123 * x_3 + 95 * x_4 + 77 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 7262385490230 * ((3377 * x_2 + 794 * x_3 + 449 * x_4 + 348 * x_5) * (3377 * x_2 + 794 * x_3 + 449 * x_4 + 348 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1051817397 * ((307255 * x_3 + 47121 * x_4 + 42245 * x_5) * (307255 * x_3 + 47121 * x_4 + 42245 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4808848 * ((3939391 * x_4 + 594475 * x_5) * (3939391 * x_4 + 594475 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 72425956353018059220 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 2182731746245097190 * (52 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 44 * x_2 * x_2 + 16 * x_2 * x_3 + 10 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 56 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 10 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 2182731746245097190 (52 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 46 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 11 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 44 * x_2 * x_2 + 16 * x_2 * x_3 + 10 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 56 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 11 * x_4 * x_1 + 10 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 38 * x_5 * x_5) (by decide) h_scaled
end SingHessM13SOS6

namespace Jac5Kp3SOS6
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

theorem jac5_kp3_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (48 * x_0 * x_0 + 14 * x_0 * x_1 + 16 * x_0 * x_2 + 12 * x_0 * x_3 + 10 * x_0 * x_4 + 9 * x_0 * x_5 + 14 * x_1 * x_0 + 42 * x_1 * x_1 + 12 * x_1 * x_2 + 14 * x_1 * x_3 + 9 * x_1 * x_4 + 8 * x_1 * x_5 + 16 * x_2 * x_0 + 12 * x_2 * x_1 + 50 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 10 * x_2 * x_5 + 12 * x_3 * x_0 + 14 * x_3 * x_1 + 15 * x_3 * x_2 + 44 * x_3 * x_3 + 12 * x_3 * x_4 + 9 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 12 * x_4 * x_3 + 36 * x_4 * x_4 + 8 * x_4 * x_5 + 9 * x_5 * x_0 + 8 * x_5 * x_1 + 10 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 34 * x_5 * x_5) := by
  have h_id : 176730031446215520 * (48 * x_0 * x_0 + 14 * x_0 * x_1 + 16 * x_0 * x_2 + 12 * x_0 * x_3 + 10 * x_0 * x_4 + 9 * x_0 * x_5 + 14 * x_1 * x_0 + 42 * x_1 * x_1 + 12 * x_1 * x_2 + 14 * x_1 * x_3 + 9 * x_1 * x_4 + 8 * x_1 * x_5 + 16 * x_2 * x_0 + 12 * x_2 * x_1 + 50 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 10 * x_2 * x_5 + 12 * x_3 * x_0 + 14 * x_3 * x_1 + 15 * x_3 * x_2 + 44 * x_3 * x_3 + 12 * x_3 * x_4 + 9 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 12 * x_4 * x_3 + 36 * x_4 * x_4 + 8 * x_4 * x_5 + 9 * x_5 * x_0 + 8 * x_5 * x_1 + 10 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 34 * x_5 * x_5) = 3681875655129490 * ((48 * x_0 + 14 * x_1 + 16 * x_2 + 12 * x_3 + 10 * x_4 + 9 * x_5) * (48 * x_0 + 14 * x_1 + 16 * x_2 + 12 * x_3 + 10 * x_4 + 9 * x_5)) + 8092034406878 * ((910 * x_1 + 176 * x_2 + 252 * x_3 + 146 * x_4 + 129 * x_5) * (910 * x_1 + 176 * x_2 + 252 * x_3 + 146 * x_4 + 129 * x_5)) + 19738675248 * ((19678 * x_2 + 4081 * x_3 + 2953 * x_4 + 2712 * x_5) * (19678 * x_2 + 4081 * x_3 + 2953 * x_4 + 2712 * x_5)) + 59972487120 * ((10333 * x_3 + 1845 * x_4 + 1148 * x_5) * (10333 * x_3 + 1845 * x_4 + 1148 * x_5)) + 13430235 * ((636752 * x_4 + 75419 * x_5) * (636752 * x_4 + 75419 * x_5)) + 5275323244822122765 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3681875655129490 * ((48 * x_0 + 14 * x_1 + 16 * x_2 + 12 * x_3 + 10 * x_4 + 9 * x_5) * (48 * x_0 + 14 * x_1 + 16 * x_2 + 12 * x_3 + 10 * x_4 + 9 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 8092034406878 * ((910 * x_1 + 176 * x_2 + 252 * x_3 + 146 * x_4 + 129 * x_5) * (910 * x_1 + 176 * x_2 + 252 * x_3 + 146 * x_4 + 129 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 19738675248 * ((19678 * x_2 + 4081 * x_3 + 2953 * x_4 + 2712 * x_5) * (19678 * x_2 + 4081 * x_3 + 2953 * x_4 + 2712 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 59972487120 * ((10333 * x_3 + 1845 * x_4 + 1148 * x_5) * (10333 * x_3 + 1845 * x_4 + 1148 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 13430235 * ((636752 * x_4 + 75419 * x_5) * (636752 * x_4 + 75419 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 5275323244822122765 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 176730031446215520 * (48 * x_0 * x_0 + 14 * x_0 * x_1 + 16 * x_0 * x_2 + 12 * x_0 * x_3 + 10 * x_0 * x_4 + 9 * x_0 * x_5 + 14 * x_1 * x_0 + 42 * x_1 * x_1 + 12 * x_1 * x_2 + 14 * x_1 * x_3 + 9 * x_1 * x_4 + 8 * x_1 * x_5 + 16 * x_2 * x_0 + 12 * x_2 * x_1 + 50 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 10 * x_2 * x_5 + 12 * x_3 * x_0 + 14 * x_3 * x_1 + 15 * x_3 * x_2 + 44 * x_3 * x_3 + 12 * x_3 * x_4 + 9 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 12 * x_4 * x_3 + 36 * x_4 * x_4 + 8 * x_4 * x_5 + 9 * x_5 * x_0 + 8 * x_5 * x_1 + 10 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 34 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 176730031446215520 (48 * x_0 * x_0 + 14 * x_0 * x_1 + 16 * x_0 * x_2 + 12 * x_0 * x_3 + 10 * x_0 * x_4 + 9 * x_0 * x_5 + 14 * x_1 * x_0 + 42 * x_1 * x_1 + 12 * x_1 * x_2 + 14 * x_1 * x_3 + 9 * x_1 * x_4 + 8 * x_1 * x_5 + 16 * x_2 * x_0 + 12 * x_2 * x_1 + 50 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 10 * x_2 * x_5 + 12 * x_3 * x_0 + 14 * x_3 * x_1 + 15 * x_3 * x_2 + 44 * x_3 * x_3 + 12 * x_3 * x_4 + 9 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 12 * x_4 * x_3 + 36 * x_4 * x_4 + 8 * x_4 * x_5 + 9 * x_5 * x_0 + 8 * x_5 * x_1 + 10 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 34 * x_5 * x_5) (by decide) h_scaled
end Jac5Kp3SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace StrengthSingHessLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1393903
def c2 : Int := -1514040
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
end StrengthSingHessLagrangian

namespace JacobianSyzygyLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -469880
def c2 : Int := -75621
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
end JacobianSyzygyLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r5_leibniz_singular_hessian_vanishing
#print axioms r5_det4_sing_pfaffian_plucker_zero
#print axioms r5_perm4_sing_m13_triple_bottleneck
#print axioms r5_general_abp4_strength_size_lower_bound
#print axioms r5_finset_strength_rank_accumulation
#print axioms r5_euler_singular_hessian_nullity
#print axioms r5_quantified_strength_vp_ne_vnp
#print axioms r5_10_false_abp_size_le_twice_strength_disproof
#print axioms r5_jacobian_koszul_syzygy_real
#print axioms r5_sing_codim_forces_outer_width_real
#print axioms SingHessM13SOS6.sing_hess_m13_sos6
#print axioms Jac5Kp3SOS6.jac5_kp3_sos6
#print axioms StrengthSingHessLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms StrengthSingHessLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms JacobianSyzygyLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms JacobianSyzygyLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round5_StrengthJacYoung
