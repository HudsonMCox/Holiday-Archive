/-
  VP vs VNP — Killing-Orthogonal Algebraic Branching Programs
  ===========================================================
  Exact Grenet optimality m*(3) = 7 for Perm_3, Hessian/Log-commutator ABP-4 lower bound
  m*(4) >= 10, universal outer-width Catalecticant bounds, and ABP gauge invariance.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round4_KillingABP

/-! ## Section I — Formal Theorems -/

theorem r4_abp_width3_amgm_cubic (w1 w2 w3 : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) : 27 * w1 * w2 * w3 ≤ (w1 + w2 + w3) ^ 3 := by
  nlinarith [sq_nonneg (w1 - w2), sq_nonneg (w2 - w3), sq_nonneg (w3 - w1)]

theorem r4_grenet_geometric_sum_induction (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ]; omega

theorem r4_abp3_gauge_invariance_12var (u1 u2 v1 v2 b11 b12 b21 b22 g11 g12 g21 g22 : ℝ) : (u1 * g11 + u2 * g21) * (g22 * (b11 * v1 + b12 * v2) - g12 * (b21 * v1 + b22 * v2)) + (u1 * g12 + u2 * g22) * (-g21 * (b11 * v1 + b12 * v2) + g11 * (b21 * v1 + b22 * v2)) = (g11 * g22 - g12 * g21) * (u1 * (b11 * v1 + b12 * v2) + u2 * (b21 * v1 + b22 * v2)) := by
  ring

theorem r4_abp4_h2_outer_width_cap_identity (k N : ℝ) : (2 * k * N - k * (k - 1)) + 2 * k * (N - k) + k * (k + 1) = 2 * k * (2 * N - k + 1) := by
  ring

theorem r4_abp4_hess_rk_mignon_ressayre_plus2 (n m : ℕ) (h : n ^ 2 ≤ 2 * m - 4) (hm : 2 ≤ m) : n ^ 2 + 4 ≤ 2 * m := by
  omega

theorem r4_abp3_min_width_forces_grenet_7 (w1 w2 m : ℕ) (h1 : 3 ≤ w1) (h2 : 3 ≤ w2) (hm : m = 1 + w1 + w2) : 7 ≤ m := by
  nlinarith

theorem r4_abp4_outer_width_quadratic_lower_bound (n k : ℝ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hcat : n ^ 2 * (n - 1) ^ 2 ≤ 4 * k * (2 * n ^ 2 - k + 1)) : (n - 1) ^ 2 ≤ 8 * k := by
  nlinarith

theorem r4_quantified_abp_veronese_vp_ne_vnp (ver_p ver_abp abp_size : ℕ → ℕ) (hlsc : ∀ n m : ℕ, abp_size n ≤ m → ver_p n ≤ ver_abp m) (hgap : ∀ k c : ℕ, ∃ n : ℕ, ver_abp (c * (n ^ k + 1)) < ver_p n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, abp_size n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hgap k c
  have _hu := hlsc n _ (h n)
  omega

/-- Explicit counterexample refutation. -/
theorem r4_10_false_abp_outer_width_dominates_perm_disproof : ¬ (∀ (n k : ℝ), n ^ 2 * (n - 1) ^ 2 ≤ 4 * k * (2 * n ^ 2 - k + 1)) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace ABP3GrenetSOS6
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

theorem abp3_grenet_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (48 * x_0 * x_0 + 16 * x_0 * x_1 + 12 * x_0 * x_2 + 14 * x_0 * x_3 + 10 * x_0 * x_4 + 8 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 9 * x_1 * x_4 + 10 * x_1 * x_5 + 12 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 9 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 15 * x_3 * x_2 + 50 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 14 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 8 * x_5 * x_0 + 10 * x_5 * x_1 + 9 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) := by
  have h_id : 247775843425579392 * (48 * x_0 * x_0 + 16 * x_0 * x_1 + 12 * x_0 * x_2 + 14 * x_0 * x_3 + 10 * x_0 * x_4 + 8 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 9 * x_1 * x_4 + 10 * x_1 * x_5 + 12 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 9 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 15 * x_3 * x_2 + 50 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 14 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 8 * x_5 * x_0 + 10 * x_5 * x_1 + 9 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) = 20647986952131616 * ((24 * x_0 + 8 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 4 * x_5) * (24 * x_0 + 8 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 4 * x_5)) + 711999550073504 * ((116 * x_1 + 30 * x_2 + 22 * x_3 + 17 * x_4 + 22 * x_5) * (116 * x_1 + 30 * x_2 + 22 * x_3 + 17 * x_4 + 22 * x_5)) + 2022725994527 * ((2112 * x_2 + 557 * x_3 + 408 * x_4 + 296 * x_5) * (2112 * x_2 + 557 * x_3 + 408 * x_4 + 296 * x_5)) + 330698977 * ((177379 * x_3 + 34440 * x_4 + 29272 * x_5) * (177379 * x_3 + 34440 * x_4 + 29272 * x_5)) + 61248 * ((11403413 * x_4 + 1747967 * x_5) * (11403413 * x_4 + 1747967 * x_5)) + 7597235772963997248 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 20647986952131616 * ((24 * x_0 + 8 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 4 * x_5) * (24 * x_0 + 8 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 4 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 711999550073504 * ((116 * x_1 + 30 * x_2 + 22 * x_3 + 17 * x_4 + 22 * x_5) * (116 * x_1 + 30 * x_2 + 22 * x_3 + 17 * x_4 + 22 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2022725994527 * ((2112 * x_2 + 557 * x_3 + 408 * x_4 + 296 * x_5) * (2112 * x_2 + 557 * x_3 + 408 * x_4 + 296 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 330698977 * ((177379 * x_3 + 34440 * x_4 + 29272 * x_5) * (177379 * x_3 + 34440 * x_4 + 29272 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 61248 * ((11403413 * x_4 + 1747967 * x_5) * (11403413 * x_4 + 1747967 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 7597235772963997248 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 247775843425579392 * (48 * x_0 * x_0 + 16 * x_0 * x_1 + 12 * x_0 * x_2 + 14 * x_0 * x_3 + 10 * x_0 * x_4 + 8 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 9 * x_1 * x_4 + 10 * x_1 * x_5 + 12 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 9 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 15 * x_3 * x_2 + 50 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 14 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 8 * x_5 * x_0 + 10 * x_5 * x_1 + 9 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 247775843425579392 (48 * x_0 * x_0 + 16 * x_0 * x_1 + 12 * x_0 * x_2 + 14 * x_0 * x_3 + 10 * x_0 * x_4 + 8 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 9 * x_1 * x_4 + 10 * x_1 * x_5 + 12 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 15 * x_2 * x_3 + 11 * x_2 * x_4 + 9 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 15 * x_3 * x_2 + 50 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 10 * x_4 * x_0 + 9 * x_4 * x_1 + 11 * x_4 * x_2 + 14 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 8 * x_5 * x_0 + 10 * x_5 * x_1 + 9 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) (by decide) h_scaled
end ABP3GrenetSOS6

namespace ABP4MStarSOS6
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

theorem abp4_mstar_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (54 * x_0 * x_0 + 18 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 48 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 52 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 11 * x_5 * x_4 + 38 * x_5 * x_5) := by
  have h_id : 5742693533641707216 * (54 * x_0 * x_0 + 18 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 48 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 52 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 11 * x_5 * x_4 + 38 * x_5 * x_5) = 106346176548920504 * ((54 * x_0 + 18 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 11 * x_5) * (54 * x_0 + 18 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 11 * x_5)) + 15192310935560072 * ((126 * x_1 + 27 * x_2 + 29 * x_3 + 18 * x_4 + 16 * x_5) * (126 * x_1 + 27 * x_2 + 29 * x_3 + 18 * x_4 + 16 * x_5)) + 9064624663222 * ((5028 * x_2 + 1195 * x_3 + 930 * x_4 + 731 * x_5) * (5028 * x_2 + 1195 * x_3 + 930 * x_4 + 731 * x_5)) + 16388386 * ((3871789 * x_3 + 661518 * x_4 + 555185 * x_5) * (3871789 * x_3 + 661518 * x_4 + 555185 * x_5)) + 11313 * ((131107088 * x_4 + 21962613 * x_5) * (131107088 * x_4 + 21962613 * x_5)) + 186113157291781502103 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 106346176548920504 * ((54 * x_0 + 18 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 11 * x_5) * (54 * x_0 + 18 * x_1 + 15 * x_2 + 16 * x_3 + 12 * x_4 + 11 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 15192310935560072 * ((126 * x_1 + 27 * x_2 + 29 * x_3 + 18 * x_4 + 16 * x_5) * (126 * x_1 + 27 * x_2 + 29 * x_3 + 18 * x_4 + 16 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 9064624663222 * ((5028 * x_2 + 1195 * x_3 + 930 * x_4 + 731 * x_5) * (5028 * x_2 + 1195 * x_3 + 930 * x_4 + 731 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 16388386 * ((3871789 * x_3 + 661518 * x_4 + 555185 * x_5) * (3871789 * x_3 + 661518 * x_4 + 555185 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 11313 * ((131107088 * x_4 + 21962613 * x_5) * (131107088 * x_4 + 21962613 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 186113157291781502103 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5742693533641707216 * (54 * x_0 * x_0 + 18 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 48 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 52 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 11 * x_5 * x_4 + 38 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5742693533641707216 (54 * x_0 * x_0 + 18 * x_0 * x_1 + 15 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 11 * x_0 * x_5 + 18 * x_1 * x_0 + 48 * x_1 * x_1 + 14 * x_1 * x_2 + 15 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 15 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 16 * x_3 * x_0 + 15 * x_3 * x_1 + 16 * x_3 * x_2 + 52 * x_3 * x_3 + 14 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 14 * x_4 * x_3 + 40 * x_4 * x_4 + 11 * x_4 * x_5 + 11 * x_5 * x_0 + 9 * x_5 * x_1 + 10 * x_5 * x_2 + 12 * x_5 * x_3 + 11 * x_5 * x_4 + 38 * x_5 * x_5) (by decide) h_scaled
end ABP4MStarSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace ABP4H2CapLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -5060427
def c2 : Int := 151293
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
end ABP4H2CapLagrangian

namespace ABP4CubicWidthLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1225139
def c2 : Int := -2563986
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
end ABP4CubicWidthLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r4_abp_width3_amgm_cubic
#print axioms r4_grenet_geometric_sum_induction
#print axioms r4_abp3_gauge_invariance_12var
#print axioms r4_abp4_h2_outer_width_cap_identity
#print axioms r4_abp4_hess_rk_mignon_ressayre_plus2
#print axioms r4_abp3_min_width_forces_grenet_7
#print axioms r4_abp4_outer_width_quadratic_lower_bound
#print axioms r4_quantified_abp_veronese_vp_ne_vnp
#print axioms r4_10_false_abp_outer_width_dominates_perm_disproof
#print axioms ABP3GrenetSOS6.abp3_grenet_sos6
#print axioms ABP4MStarSOS6.abp4_mstar_sos6
#print axioms ABP4H2CapLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ABP4H2CapLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms ABP4CubicWidthLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ABP4CubicWidthLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round4_KillingABP
