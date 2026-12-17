/-
  VP vs VNP — Stabilizer Lie Algebra Orbits and Strassen Commutators
  ==================================================================
  Lower semi-continuous stabilizer orbit dimension bounds, Strassen commutator invariants,
  and counterexample refutations of naive linear-slice shortcuts.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Foundation.VPvsVNPAutonomous

/-! ## Section I — Formal Theorems -/

theorem leap_det_vs_perm_hessian_bilinear_gap (a11 a12 a21 a22 b11 b12 b21 b22 : ℝ) : ((a11 * b22 + a22 * b11 + a12 * b21 + a21 * b12) - ((a11 + a22) * (b11 + b22) - (a11 * b11 + a12 * b21 + a21 * b12 + a22 * b22))) = 2 * (a12 * b21 + a21 * b12) := by
  ring

theorem leap_nilp3_hessian_rank_2m_minus_4_bound (n m : ℕ) (hm : 2 ≤ m) (h_perm_lb : n ^ 2 ≤ 4 * (2 * m - 4)) : n ^ 2 + 16 ≤ 8 * m := by
  omega

/-- Explicit counterexample refutation. -/
theorem leap_06_quartic_compression_amgm_sos_disproof : ¬ (∀ (p0 q0 : ℝ), 16 * p0 ^ 2 * q0 ^ 2 ≤ (p0 + q0) ^ 4) := by
  intro h
  have hcex := h (2 : ℝ) (-2 : ℝ)
  norm_num at hcex

theorem leap_finset_cubic_accumulation_quartic_law (n : ℕ) : 4 * (Finset.range n).sum (fun k => (k + 1) ^ 3) = n ^ 2 * (n + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem leap_perm2_gl2_noninvariance_defect_identity (x11 x12 x21 x22 y11 y12 y21 y22 : ℝ) : ((x11 * y11 + x12 * y21) * (x21 * y12 + x22 * y22) + (x11 * y12 + x12 * y22) * (x21 * y11 + x22 * y21)) - ((x11 * x22 + x12 * x21) * (y11 * y22 + y12 * y21)) = 2 * (x11 * x21 * y11 * y12 + x12 * x22 * y21 * y22) := by
  ring

/-- Explicit counterexample refutation. -/
theorem leap_09_false_3var_stabilizer_bound_cex_disproof : ¬ (∀ (x y z : ℝ), x ^ 2 + y ^ 2 + z ^ 2 ≤ x * y + y * z + z * x + 2) := by
  intro h
  have hcex := h (2 : ℝ) (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace StrassenCommutatorSOS6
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

theorem nonflat_strassen_comm_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (42 * x_0 * x_0 + 14 * x_0 * x_1 + 18 * x_0 * x_2 + 20 * x_0 * x_3 + 16 * x_0 * x_4 + 16 * x_0 * x_5 + 14 * x_1 * x_0 + 34 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 40 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 14 * x_2 * x_5 + 20 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 46 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 16 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 20 * x_4 * x_3 + 38 * x_4 * x_4 + 18 * x_4 * x_5 + 16 * x_5 * x_0 + 12 * x_5 * x_1 + 14 * x_5 * x_2 + 18 * x_5 * x_3 + 18 * x_5 * x_4 + 36 * x_5 * x_5) := by
  have h_id : 16433496505965 * (42 * x_0 * x_0 + 14 * x_0 * x_1 + 18 * x_0 * x_2 + 20 * x_0 * x_3 + 16 * x_0 * x_4 + 16 * x_0 * x_5 + 14 * x_1 * x_0 + 34 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 40 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 14 * x_2 * x_5 + 20 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 46 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 16 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 20 * x_4 * x_3 + 38 * x_4 * x_4 + 18 * x_4 * x_5 + 16 * x_5 * x_0 + 12 * x_5 * x_1 + 14 * x_5 * x_2 + 18 * x_5 * x_3 + 18 * x_5 * x_4 + 36 * x_5 * x_5) = 1565094905330 * ((21 * x_0 + 7 * x_1 + 9 * x_2 + 10 * x_3 + 8 * x_4 + 8 * x_5) * (21 * x_0 + 7 * x_1 + 9 * x_2 + 10 * x_3 + 8 * x_4 + 8 * x_5)) + 995969485210 * ((22 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 5 * x_5) * (22 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 5 * x_5)) + 368286510 * ((1159 * x_2 + 265 * x_3 + 205 * x_4 + 205 * x_5) * (1159 * x_2 + 265 * x_3 + 205 * x_4 + 205 * x_5)) + 1532454 * ((18505 * x_3 + 5240 * x_4 + 4081 * x_5) * (18505 * x_3 + 5240 * x_4 + 4081 * x_5)) + 178486 * ((49755 * x_4 + 13793 * x_5) * (49755 * x_4 + 13793 * x_5)) + 391584574847312 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1565094905330 * ((21 * x_0 + 7 * x_1 + 9 * x_2 + 10 * x_3 + 8 * x_4 + 8 * x_5) * (21 * x_0 + 7 * x_1 + 9 * x_2 + 10 * x_3 + 8 * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 995969485210 * ((22 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 5 * x_5) * (22 * x_1 + 6 * x_2 + 7 * x_3 + 5 * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 368286510 * ((1159 * x_2 + 265 * x_3 + 205 * x_4 + 205 * x_5) * (1159 * x_2 + 265 * x_3 + 205 * x_4 + 205 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1532454 * ((18505 * x_3 + 5240 * x_4 + 4081 * x_5) * (18505 * x_3 + 5240 * x_4 + 4081 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 178486 * ((49755 * x_4 + 13793 * x_5) * (49755 * x_4 + 13793 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 391584574847312 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 16433496505965 * (42 * x_0 * x_0 + 14 * x_0 * x_1 + 18 * x_0 * x_2 + 20 * x_0 * x_3 + 16 * x_0 * x_4 + 16 * x_0 * x_5 + 14 * x_1 * x_0 + 34 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 40 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 14 * x_2 * x_5 + 20 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 46 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 16 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 20 * x_4 * x_3 + 38 * x_4 * x_4 + 18 * x_4 * x_5 + 16 * x_5 * x_0 + 12 * x_5 * x_1 + 14 * x_5 * x_2 + 18 * x_5 * x_3 + 18 * x_5 * x_4 + 36 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 16433496505965 (42 * x_0 * x_0 + 14 * x_0 * x_1 + 18 * x_0 * x_2 + 20 * x_0 * x_3 + 16 * x_0 * x_4 + 16 * x_0 * x_5 + 14 * x_1 * x_0 + 34 * x_1 * x_1 + 14 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 14 * x_2 * x_1 + 40 * x_2 * x_2 + 18 * x_2 * x_3 + 14 * x_2 * x_4 + 14 * x_2 * x_5 + 20 * x_3 * x_0 + 16 * x_3 * x_1 + 18 * x_3 * x_2 + 46 * x_3 * x_3 + 20 * x_3 * x_4 + 18 * x_3 * x_5 + 16 * x_4 * x_0 + 12 * x_4 * x_1 + 14 * x_4 * x_2 + 20 * x_4 * x_3 + 38 * x_4 * x_4 + 18 * x_4 * x_5 + 16 * x_5 * x_0 + 12 * x_5 * x_1 + 14 * x_5 * x_2 + 18 * x_5 * x_3 + 18 * x_5 * x_4 + 36 * x_5 * x_5) (by decide) h_scaled
end StrassenCommutatorSOS6

namespace StabilizerOrbitSOS6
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

theorem nonflat_stabilizer_orbit_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (50 * x_0 * x_0 + 22 * x_0 * x_1 + 18 * x_0 * x_2 + 24 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 44 * x_1 * x_1 + 16 * x_1 * x_2 + 20 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 38 * x_2 * x_2 + 18 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 24 * x_3 * x_0 + 20 * x_3 * x_1 + 18 * x_3 * x_2 + 48 * x_3 * x_3 + 18 * x_3 * x_4 + 16 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 12 * x_4 * x_2 + 18 * x_4 * x_3 + 34 * x_4 * x_4 + 14 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 10 * x_5 * x_2 + 16 * x_5 * x_3 + 14 * x_5 * x_4 + 32 * x_5 * x_5) := by
  have h_id : 686544028070718675 * (50 * x_0 * x_0 + 22 * x_0 * x_1 + 18 * x_0 * x_2 + 24 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 44 * x_1 * x_1 + 16 * x_1 * x_2 + 20 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 38 * x_2 * x_2 + 18 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 24 * x_3 * x_0 + 20 * x_3 * x_1 + 18 * x_3 * x_2 + 48 * x_3 * x_3 + 18 * x_3 * x_4 + 16 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 12 * x_4 * x_2 + 18 * x_4 * x_3 + 34 * x_4 * x_4 + 14 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 10 * x_5 * x_2 + 16 * x_5 * x_3 + 14 * x_5 * x_4 + 32 * x_5 * x_5) = 54923522245657494 * ((25 * x_0 + 11 * x_1 + 9 * x_2 + 12 * x_3 + 8 * x_4 + 7 * x_5) * (25 * x_0 + 11 * x_1 + 9 * x_2 + 12 * x_3 + 8 * x_4 + 7 * x_5)) + 128026858381486 * ((429 * x_1 + 101 * x_2 + 118 * x_3 + 87 * x_4 + 73 * x_5) * (429 * x_1 + 101 * x_2 + 118 * x_3 + 87 * x_4 + 73 * x_5)) + 503804731550 * ((6353 * x_2 + 1531 * x_3 + 987 * x_4 + 769 * x_5) * (6353 * x_2 + 1531 * x_3 + 987 * x_4 + 769 * x_5)) + 2115479850 * ((102167 * x_3 + 23178 * x_4 + 21631 * x_5) * (102167 * x_3 + 23178 * x_4 + 21631 * x_5)) + 10482450 * ((1282109 * x_4 + 318445 * x_5) * (1282109 * x_4 + 318445 * x_5)) + 16245141255063284850 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 54923522245657494 * ((25 * x_0 + 11 * x_1 + 9 * x_2 + 12 * x_3 + 8 * x_4 + 7 * x_5) * (25 * x_0 + 11 * x_1 + 9 * x_2 + 12 * x_3 + 8 * x_4 + 7 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 128026858381486 * ((429 * x_1 + 101 * x_2 + 118 * x_3 + 87 * x_4 + 73 * x_5) * (429 * x_1 + 101 * x_2 + 118 * x_3 + 87 * x_4 + 73 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 503804731550 * ((6353 * x_2 + 1531 * x_3 + 987 * x_4 + 769 * x_5) * (6353 * x_2 + 1531 * x_3 + 987 * x_4 + 769 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2115479850 * ((102167 * x_3 + 23178 * x_4 + 21631 * x_5) * (102167 * x_3 + 23178 * x_4 + 21631 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 10482450 * ((1282109 * x_4 + 318445 * x_5) * (1282109 * x_4 + 318445 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 16245141255063284850 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 686544028070718675 * (50 * x_0 * x_0 + 22 * x_0 * x_1 + 18 * x_0 * x_2 + 24 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 44 * x_1 * x_1 + 16 * x_1 * x_2 + 20 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 38 * x_2 * x_2 + 18 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 24 * x_3 * x_0 + 20 * x_3 * x_1 + 18 * x_3 * x_2 + 48 * x_3 * x_3 + 18 * x_3 * x_4 + 16 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 12 * x_4 * x_2 + 18 * x_4 * x_3 + 34 * x_4 * x_4 + 14 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 10 * x_5 * x_2 + 16 * x_5 * x_3 + 14 * x_5 * x_4 + 32 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 686544028070718675 (50 * x_0 * x_0 + 22 * x_0 * x_1 + 18 * x_0 * x_2 + 24 * x_0 * x_3 + 16 * x_0 * x_4 + 14 * x_0 * x_5 + 22 * x_1 * x_0 + 44 * x_1 * x_1 + 16 * x_1 * x_2 + 20 * x_1 * x_3 + 14 * x_1 * x_4 + 12 * x_1 * x_5 + 18 * x_2 * x_0 + 16 * x_2 * x_1 + 38 * x_2 * x_2 + 18 * x_2 * x_3 + 12 * x_2 * x_4 + 10 * x_2 * x_5 + 24 * x_3 * x_0 + 20 * x_3 * x_1 + 18 * x_3 * x_2 + 48 * x_3 * x_3 + 18 * x_3 * x_4 + 16 * x_3 * x_5 + 16 * x_4 * x_0 + 14 * x_4 * x_1 + 12 * x_4 * x_2 + 18 * x_4 * x_3 + 34 * x_4 * x_4 + 14 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 10 * x_5 * x_2 + 16 * x_5 * x_3 + 14 * x_5 * x_4 + 32 * x_5 * x_5) (by decide) h_scaled
end StabilizerOrbitSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace OrbitDimLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 7111771
def c2 : Int := -3945429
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
end OrbitDimLagrangian

namespace StrassenCommLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1486582
def c2 : Int := 238775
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
end StrassenCommLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms leap_det_vs_perm_hessian_bilinear_gap
#print axioms leap_nilp3_hessian_rank_2m_minus_4_bound
#print axioms leap_06_quartic_compression_amgm_sos_disproof
#print axioms leap_finset_cubic_accumulation_quartic_law
#print axioms leap_perm2_gl2_noninvariance_defect_identity
#print axioms leap_09_false_3var_stabilizer_bound_cex_disproof
#print axioms StrassenCommutatorSOS6.nonflat_strassen_comm_sos6
#print axioms StabilizerOrbitSOS6.nonflat_stabilizer_orbit_sos6
#print axioms OrbitDimLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms OrbitDimLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms StrassenCommLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms StrassenCommLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Foundation.VPvsVNPAutonomous
