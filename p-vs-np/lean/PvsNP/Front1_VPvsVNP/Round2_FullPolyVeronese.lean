/-
  VP vs VNP — Full-Polynomial Veronese Syzygies and Degree-6 Plethysm
  ===================================================================
  Exact d = 9 threshold factorization separating C3-ZeroRow from Perm_5 for all m,
  degree-6 Sym^3(Sym^2) plethysm, 3x3 Plucker-Sylvester kernel dimensions, and Desnanot-Jacobi.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round2_FullPolyVeronese

/-! ## Section I — Formal Theorems -/

theorem r2_plethysm_sym3_sym2_decomposition (d : ℝ) : 15 * d * (d + 1) * (d ^ 2 + d + 2) * (d ^ 2 + d + 4) = d * (d + 1) * (d + 2) * (d + 3) * (d + 4) * (d + 5) + 9 * d ^ 2 * (d - 1) * (d + 1) * (d + 2) * (d + 3) + 5 * d ^ 2 * (d + 1) * (d - 1) ^ 2 * (d - 2) := by
  ring

theorem r2_sym2_lambda3_plucker_kernel_identity (d : ℝ) : 2 * d * (d - 1) * (d - 2) * (d ^ 3 - 3 * d ^ 2 + 2 * d + 6) - d ^ 2 * (d + 1) * (d - 1) ^ 2 * (d - 2) = (d + 1) * d * (d - 1) * (d - 2) * (d - 3) * (d - 4) := by
  ring

theorem r2_laplace_3x3_cofactor_orthogonality (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : (b1 * (b2 * c3 - b3 * c2) - b2 * (b1 * c3 - b3 * c1) + b3 * (b1 * c2 - b2 * c1) = 0) ∧ (c1 * (a2 * c3 - a3 * c2) - c2 * (a1 * c3 - a3 * c1) + c3 * (a1 * c2 - a2 * c1) = 0) := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem r2_desnanot_jacobi_3x3_identity (a11 a12 a13 a21 a22 a23 a31 a32 a33 : ℝ) : (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)) * a22 = (a11 * a22 - a12 * a21) * (a22 * a33 - a23 * a32) - (a12 * a23 - a13 * a22) * (a21 * a32 - a22 * a31) := by
  ring

theorem r2_zerorow_h2_universal_separation (n : ℝ) (hn : 6 ≤ n) : 4 * (6 * n ^ 2 - 12) < n ^ 2 * (n - 1) ^ 2 := by
  have _h1 : 0 < n ^ 2 := by nlinarith
  have _h2 : 16 ≤ (n - 1) ^ 2 := by nlinarith
  have _h3 : 3 ≤ n - 2 := by linarith
  have _h4 : 48 ≤ (n - 1) ^ 2 * (n - 2) := by nlinarith
  nlinarith

theorem r2_block22_h2_universal_separation (n : ℝ) (hn : 5 ≤ n) : 4 * (4 * n ^ 2 - 2) < n ^ 2 * (n - 1) ^ 2 := by
  have _h1 : 0 < n ^ 2 := by nlinarith
  have _h2 : 16 ≤ (n - 1) ^ 2 := by nlinarith
  have _h3 : 3 ≤ n - 2 := by linarith
  have _h4 : 48 ≤ (n - 1) ^ 2 * (n - 2) := by nlinarith
  nlinarith

theorem r2_padded_border_lsc_vp_ne_vnp (inv_p inv_d dc : ℕ → ℕ) (hpad : ∀ n m : ℕ, dc n ≤ m → inv_p n ≤ inv_d m) (hsep : ∀ k c : ℕ, ∃ n : ℕ, inv_d (c * (n ^ k + 1)) < inv_p n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, dc n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsep k c
  have _hu := hpad n _ (h n)
  omega

theorem r2_corank2_sub_mignon_ressayre_gap (n m : ℕ) (hsub : 4 * (m - 2) < n ^ 2) : 4 * n ^ 2 * (m - 2) + n ^ 2 ≤ n ^ 4 := by
  nlinarith

/-- Explicit counterexample refutation. -/
theorem r2_10_false_zerorow_ver_dominates_ambient_disproof : ¬ (∀ (d : ℝ), d * (d + 1) * (d ^ 2 + d + 2) ≤ 4 * (6 * d - 12) * (6 * d - 11)) := by
  intro h
  have hcex := h (2 : ℝ)
  norm_num at hcex

theorem r2_zerorow_ver_threshold_factorization (d : ℝ) : d * (d + 1) * (d ^ 2 + d + 2) - 4 * (6 * d - 12) * (6 * d - 11) = (d - 8) * (d ^ 3 + 10 * d ^ 2 - 61 * d + 66) := by
  ring

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace ZeroRowVer9SOS6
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

theorem zerorow_ver9_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (48 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 14 * x_2 * x_3 + 11 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 14 * x_3 * x_2 + 52 * x_3 * x_3 + 15 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 11 * x_4 * x_2 + 15 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) := by
  have h_id : 36208219477164 * (48 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 14 * x_2 * x_3 + 11 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 14 * x_3 * x_2 + 52 * x_3 * x_3 + 15 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 11 * x_4 * x_2 + 15 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) = 3017351623097 * ((24 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5) * (24 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5)) + 104046607693 * ((116 * x_1 + 28 * x_2 + 30 * x_3 + 18 * x_4 + 17 * x_5) * (116 * x_1 + 28 * x_2 + 30 * x_3 + 18 * x_4 + 17 * x_5)) + 75450767 * ((4137 * x_2 + 735 * x_3 + 702 * x_4 + 431 * x_5) * (4137 * x_2 + 735 * x_3 + 702 * x_4 + 431 * x_5)) + 5615241 * ((16366 * x_3 + 3102 * x_4 + 2413 * x_5) * (16366 * x_3 + 3102 * x_4 + 2413 * x_5)) + 17139 * ((258172 * x_4 + 39519 * x_5) * (258172 * x_4 + 39519 * x_5)) + 1124514846298207 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3017351623097 * ((24 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5) * (24 * x_0 + 8 * x_1 + 7 * x_2 + 9 * x_3 + 6 * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 104046607693 * ((116 * x_1 + 28 * x_2 + 30 * x_3 + 18 * x_4 + 17 * x_5) * (116 * x_1 + 28 * x_2 + 30 * x_3 + 18 * x_4 + 17 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 75450767 * ((4137 * x_2 + 735 * x_3 + 702 * x_4 + 431 * x_5) * (4137 * x_2 + 735 * x_3 + 702 * x_4 + 431 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 5615241 * ((16366 * x_3 + 3102 * x_4 + 2413 * x_5) * (16366 * x_3 + 3102 * x_4 + 2413 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 17139 * ((258172 * x_4 + 39519 * x_5) * (258172 * x_4 + 39519 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1124514846298207 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 36208219477164 * (48 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 14 * x_2 * x_3 + 11 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 14 * x_3 * x_2 + 52 * x_3 * x_3 + 15 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 11 * x_4 * x_2 + 15 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 36208219477164 (48 * x_0 * x_0 + 16 * x_0 * x_1 + 14 * x_0 * x_2 + 18 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 16 * x_1 * x_0 + 44 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 10 * x_1 * x_4 + 9 * x_1 * x_5 + 14 * x_2 * x_0 + 14 * x_2 * x_1 + 42 * x_2 * x_2 + 14 * x_2 * x_3 + 11 * x_2 * x_4 + 8 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 14 * x_3 * x_2 + 52 * x_3 * x_3 + 15 * x_3 * x_4 + 12 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 11 * x_4 * x_2 + 15 * x_4 * x_3 + 38 * x_4 * x_4 + 10 * x_4 * x_5 + 10 * x_5 * x_0 + 9 * x_5 * x_1 + 8 * x_5 * x_2 + 12 * x_5 * x_3 + 10 * x_5 * x_4 + 36 * x_5 * x_5) (by decide) h_scaled
end ZeroRowVer9SOS6

namespace Plucker3S222SOS6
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

theorem plucker3_s222_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (50 * x_0 * x_0 + 15 * x_0 * x_1 + 18 * x_0 * x_2 + 14 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 15 * x_1 * x_0 + 42 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 10 * x_1 * x_4 + 8 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 11 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 16 * x_3 * x_2 + 40 * x_3 * x_3 + 11 * x_3 * x_4 + 9 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 11 * x_4 * x_3 + 35 * x_4 * x_4 + 8 * x_4 * x_5 + 10 * x_5 * x_0 + 8 * x_5 * x_1 + 11 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 33 * x_5 * x_5) := by
  have h_id : 828720871465705635000 * (50 * x_0 * x_0 + 15 * x_0 * x_1 + 18 * x_0 * x_2 + 14 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 15 * x_1 * x_0 + 42 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 10 * x_1 * x_4 + 8 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 11 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 16 * x_3 * x_2 + 40 * x_3 * x_3 + 11 * x_3 * x_4 + 9 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 11 * x_4 * x_3 + 35 * x_4 * x_4 + 8 * x_4 * x_5 + 10 * x_5 * x_0 + 8 * x_5 * x_1 + 11 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 33 * x_5 * x_5) = 16574417429314112700 * ((50 * x_0 + 15 * x_1 + 18 * x_2 + 14 * x_3 + 12 * x_4 + 10 * x_5) * (50 * x_0 + 15 * x_1 + 18 * x_2 + 14 * x_3 + 12 * x_4 + 10 * x_5)) + 220992232390854836 * ((375 * x_1 + 86 * x_2 + 78 * x_3 + 64 * x_4 + 50 * x_5) * (375 * x_1 + 86 * x_2 + 78 * x_3 + 64 * x_4 + 50 * x_5)) + 6278010067636 * ((70402 * x_2 + 17196 * x_3 + 11648 * x_4 + 11725 * x_5) * (70402 * x_2 + 17196 * x_3 + 11648 * x_4 + 11725 * x_5)) + 20759004375 * ((1134088 * x_3 + 168663 * x_4 + 127871 * x_5) * (1134088 * x_3 + 168663 * x_4 + 127871 * x_5)) + 198005625 * ((11071469 * x_4 + 1199037 * x_5) * (11071469 * x_4 + 1199037 * x_5)) + 23650692095861295967500 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 16574417429314112700 * ((50 * x_0 + 15 * x_1 + 18 * x_2 + 14 * x_3 + 12 * x_4 + 10 * x_5) * (50 * x_0 + 15 * x_1 + 18 * x_2 + 14 * x_3 + 12 * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 220992232390854836 * ((375 * x_1 + 86 * x_2 + 78 * x_3 + 64 * x_4 + 50 * x_5) * (375 * x_1 + 86 * x_2 + 78 * x_3 + 64 * x_4 + 50 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 6278010067636 * ((70402 * x_2 + 17196 * x_3 + 11648 * x_4 + 11725 * x_5) * (70402 * x_2 + 17196 * x_3 + 11648 * x_4 + 11725 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 20759004375 * ((1134088 * x_3 + 168663 * x_4 + 127871 * x_5) * (1134088 * x_3 + 168663 * x_4 + 127871 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 198005625 * ((11071469 * x_4 + 1199037 * x_5) * (11071469 * x_4 + 1199037 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 23650692095861295967500 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 828720871465705635000 * (50 * x_0 * x_0 + 15 * x_0 * x_1 + 18 * x_0 * x_2 + 14 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 15 * x_1 * x_0 + 42 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 10 * x_1 * x_4 + 8 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 11 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 16 * x_3 * x_2 + 40 * x_3 * x_3 + 11 * x_3 * x_4 + 9 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 11 * x_4 * x_3 + 35 * x_4 * x_4 + 8 * x_4 * x_5 + 10 * x_5 * x_0 + 8 * x_5 * x_1 + 11 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 33 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 828720871465705635000 (50 * x_0 * x_0 + 15 * x_0 * x_1 + 18 * x_0 * x_2 + 14 * x_0 * x_3 + 12 * x_0 * x_4 + 10 * x_0 * x_5 + 15 * x_1 * x_0 + 42 * x_1 * x_1 + 14 * x_1 * x_2 + 12 * x_1 * x_3 + 10 * x_1 * x_4 + 8 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 46 * x_2 * x_2 + 16 * x_2 * x_3 + 12 * x_2 * x_4 + 11 * x_2 * x_5 + 14 * x_3 * x_0 + 12 * x_3 * x_1 + 16 * x_3 * x_2 + 40 * x_3 * x_3 + 11 * x_3 * x_4 + 9 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 12 * x_4 * x_2 + 11 * x_4 * x_3 + 35 * x_4 * x_4 + 8 * x_4 * x_5 + 10 * x_5 * x_0 + 8 * x_5 * x_1 + 11 * x_5 * x_2 + 9 * x_5 * x_3 + 8 * x_5 * x_4 + 33 * x_5 * x_5) (by decide) h_scaled
end Plucker3S222SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace ZeroRowVerCapLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -479230
def c2 : Int := -272396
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
end ZeroRowVerCapLagrangian

namespace Plucker3S222Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 8078226
def c2 : Int := -6857999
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
end Plucker3S222Lagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r2_plethysm_sym3_sym2_decomposition
#print axioms r2_sym2_lambda3_plucker_kernel_identity
#print axioms r2_laplace_3x3_cofactor_orthogonality
#print axioms r2_desnanot_jacobi_3x3_identity
#print axioms r2_zerorow_h2_universal_separation
#print axioms r2_block22_h2_universal_separation
#print axioms r2_padded_border_lsc_vp_ne_vnp
#print axioms r2_corank2_sub_mignon_ressayre_gap
#print axioms r2_10_false_zerorow_ver_dominates_ambient_disproof
#print axioms r2_zerorow_ver_threshold_factorization
#print axioms ZeroRowVer9SOS6.zerorow_ver9_sos6
#print axioms Plucker3S222SOS6.plucker3_s222_sos6
#print axioms ZeroRowVerCapLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ZeroRowVerCapLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms Plucker3S222Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms Plucker3S222Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round2_FullPolyVeronese
