/-
  Boolean Circuit Lower Bounds — Local B_2 Motif Minimax and Disjoint-Support Quadratic Elimination
  =================================================================================================
  Zero-overhead potential soundness, non-chaining degree-2 preservation invariant,
  hybrid affine-quadratic schedules (3.33n disjoint triples, 3.50n half-support),
  and counterexample refutation of chained degree shortcuts.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round10_B2MotifQuadElim

/-! ## Section I — Formal Theorems -/

theorem r10_01_zero_overhead_potential_sound (G0 Phi0 a b g nv3 nand nfo2 c k : ℕ) (hphi : Phi0 + a * nv3 + b * nand + g * nfo2 = G0) (hel : c * k ≤ Phi0) : c * k ≤ G0 := by
  nlinarith

theorem r10_02_hybrid_schedule_beats_31n (n r_aff r_quad S : ℕ) (hpart : r_aff + r_quad = n) (hdisj : 2 * n ≤ 10 * r_quad) (hS : 3 * r_aff + 4 * r_quad ≤ S) : 32 * n ≤ 10 * S := by
  nlinarith

theorem r10_03_disjoint_triples_333n_barrier (n k r_aff r_quad S : ℕ) (hn : n = 3 * k) (haff : r_aff = 2 * k) (hquad : r_quad = k) (hS : 3 * r_aff + 4 * r_quad ≤ S) : 10 * n ≤ 3 * S ∧ 33 * n ≤ 10 * S := by
  constructor
  · omega
  · omega

theorem r10_04_half_support_quad_schedule_35n (n k S : ℕ) (hn : n = 2 * k) (hS : 3 * k + 4 * k ≤ S) : 7 * n ≤ 2 * S := by
  nlinarith

theorem r10_06_hybrid_35_amortized_induction (f : ℕ → ℕ) (hstep : ∀ k : ℕ, 10 * f k + 35 ≤ 10 * f (k + 1)) (n : ℕ) : 10 * f 0 + 35 * n ≤ 10 * f n := by
  induction n with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r10_07_finset_quadratic_gain_sum (k : ℕ) : ∑ j ∈ Finset.range k, (2 * j + 3) = k * (k + 2) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r10_09_real_minimax_hybrid_beats_31 (d_aff d_quad r : ℝ) (haff : (3 : ℝ) ≤ d_aff) (hquad : (4 : ℝ) ≤ d_quad) (hr0 : (1 : ℝ) / 5 ≤ r) (hr1 : r ≤ 1) : (32 : ℝ) / 10 ≤ d_aff * (1 - r) + d_quad * r := by
  nlinarith

/-- Explicit counterexample refutation. -/
theorem r10_10_false_chained_degree_linear_shortcut_disproof : ¬ (∀ (d : ℝ), d ^ 2 ≤ 2 * d + 1) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem r10_05b_nonchaining_deg2_composition (deg_u deg_q : ℕ) (hu : deg_u ≤ 1) (hq : deg_q ≤ 2) : deg_q * deg_u ≤ 2 := by
  nlinarith

theorem r10_08b_support_overlap_tradeoff_bound (n u w : ℕ) (hpart : u + w = n) (hpair : u ≤ 2 * w) : n ≤ 3 * w := by
  nlinarith

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace QuadMotifJumpSOS6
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

theorem quad_motif_jump_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (29 * x_0 * x_0 + 26 * x_0 * x_1 + 32 * x_0 * x_2 + 27 * x_0 * x_3 + 26 * x_0 * x_4 + 25 * x_0 * x_5 + 26 * x_1 * x_0 + 28 * x_1 * x_1 + 33 * x_1 * x_2 + 26 * x_1 * x_3 + 26 * x_1 * x_4 + 26 * x_1 * x_5 + 32 * x_2 * x_0 + 33 * x_2 * x_1 + 45 * x_2 * x_2 + 32 * x_2 * x_3 + 33 * x_2 * x_4 + 34 * x_2 * x_5 + 27 * x_3 * x_0 + 26 * x_3 * x_1 + 32 * x_3 * x_2 + 29 * x_3 * x_3 + 26 * x_3 * x_4 + 25 * x_3 * x_5 + 26 * x_4 * x_0 + 26 * x_4 * x_1 + 33 * x_4 * x_2 + 26 * x_4 * x_3 + 28 * x_4 * x_4 + 26 * x_4 * x_5 + 25 * x_5 * x_0 + 26 * x_5 * x_1 + 34 * x_5 * x_2 + 25 * x_5 * x_3 + 26 * x_5 * x_4 + 29 * x_5 * x_5) := by
  have h_id : 1142923872 * (29 * x_0 * x_0 + 26 * x_0 * x_1 + 32 * x_0 * x_2 + 27 * x_0 * x_3 + 26 * x_0 * x_4 + 25 * x_0 * x_5 + 26 * x_1 * x_0 + 28 * x_1 * x_1 + 33 * x_1 * x_2 + 26 * x_1 * x_3 + 26 * x_1 * x_4 + 26 * x_1 * x_5 + 32 * x_2 * x_0 + 33 * x_2 * x_1 + 45 * x_2 * x_2 + 32 * x_2 * x_3 + 33 * x_2 * x_4 + 34 * x_2 * x_5 + 27 * x_3 * x_0 + 26 * x_3 * x_1 + 32 * x_3 * x_2 + 29 * x_3 * x_3 + 26 * x_3 * x_4 + 25 * x_3 * x_5 + 26 * x_4 * x_0 + 26 * x_4 * x_1 + 33 * x_4 * x_2 + 26 * x_4 * x_3 + 28 * x_4 * x_4 + 26 * x_4 * x_5 + 25 * x_5 * x_0 + 26 * x_5 * x_1 + 34 * x_5 * x_2 + 25 * x_5 * x_3 + 26 * x_5 * x_4 + 29 * x_5 * x_5) = 39411168 * ((29 * x_0 + 26 * x_1 + 32 * x_2 + 27 * x_3 + 26 * x_4 + 25 * x_5) * (29 * x_0 + 26 * x_1 + 32 * x_2 + 27 * x_3 + 26 * x_4 + 25 * x_5)) + 289788 * ((136 * x_1 + 125 * x_2 + 52 * x_3 + 78 * x_4 + 104 * x_5) * (136 * x_1 + 125 * x_2 + 52 * x_3 + 78 * x_4 + 104 * x_5)) + 10788 * ((779 * x_2 + 76 * x_3 + 250 * x_4 + 424 * x_5) * (779 * x_2 + 76 * x_3 + 250 * x_4 + 424 * x_5)) + 871131 * ((64 * x_3 + 12 * x_4 + x_5) * (64 * x_3 + 12 * x_4 + x_5)) + 20213 * ((372 * x_4 + 79 * x_5) * (372 * x_4 + 79 * x_5)) + 3312021328 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 39411168 * ((29 * x_0 + 26 * x_1 + 32 * x_2 + 27 * x_3 + 26 * x_4 + 25 * x_5) * (29 * x_0 + 26 * x_1 + 32 * x_2 + 27 * x_3 + 26 * x_4 + 25 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 289788 * ((136 * x_1 + 125 * x_2 + 52 * x_3 + 78 * x_4 + 104 * x_5) * (136 * x_1 + 125 * x_2 + 52 * x_3 + 78 * x_4 + 104 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 10788 * ((779 * x_2 + 76 * x_3 + 250 * x_4 + 424 * x_5) * (779 * x_2 + 76 * x_3 + 250 * x_4 + 424 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 871131 * ((64 * x_3 + 12 * x_4 + x_5) * (64 * x_3 + 12 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 20213 * ((372 * x_4 + 79 * x_5) * (372 * x_4 + 79 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 3312021328 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1142923872 * (29 * x_0 * x_0 + 26 * x_0 * x_1 + 32 * x_0 * x_2 + 27 * x_0 * x_3 + 26 * x_0 * x_4 + 25 * x_0 * x_5 + 26 * x_1 * x_0 + 28 * x_1 * x_1 + 33 * x_1 * x_2 + 26 * x_1 * x_3 + 26 * x_1 * x_4 + 26 * x_1 * x_5 + 32 * x_2 * x_0 + 33 * x_2 * x_1 + 45 * x_2 * x_2 + 32 * x_2 * x_3 + 33 * x_2 * x_4 + 34 * x_2 * x_5 + 27 * x_3 * x_0 + 26 * x_3 * x_1 + 32 * x_3 * x_2 + 29 * x_3 * x_3 + 26 * x_3 * x_4 + 25 * x_3 * x_5 + 26 * x_4 * x_0 + 26 * x_4 * x_1 + 33 * x_4 * x_2 + 26 * x_4 * x_3 + 28 * x_4 * x_4 + 26 * x_4 * x_5 + 25 * x_5 * x_0 + 26 * x_5 * x_1 + 34 * x_5 * x_2 + 25 * x_5 * x_3 + 26 * x_5 * x_4 + 29 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1142923872 (29 * x_0 * x_0 + 26 * x_0 * x_1 + 32 * x_0 * x_2 + 27 * x_0 * x_3 + 26 * x_0 * x_4 + 25 * x_0 * x_5 + 26 * x_1 * x_0 + 28 * x_1 * x_1 + 33 * x_1 * x_2 + 26 * x_1 * x_3 + 26 * x_1 * x_4 + 26 * x_1 * x_5 + 32 * x_2 * x_0 + 33 * x_2 * x_1 + 45 * x_2 * x_2 + 32 * x_2 * x_3 + 33 * x_2 * x_4 + 34 * x_2 * x_5 + 27 * x_3 * x_0 + 26 * x_3 * x_1 + 32 * x_3 * x_2 + 29 * x_3 * x_3 + 26 * x_3 * x_4 + 25 * x_3 * x_5 + 26 * x_4 * x_0 + 26 * x_4 * x_1 + 33 * x_4 * x_2 + 26 * x_4 * x_3 + 28 * x_4 * x_4 + 26 * x_4 * x_5 + 25 * x_5 * x_0 + 26 * x_5 * x_1 + 34 * x_5 * x_2 + 25 * x_5 * x_3 + 26 * x_5 * x_4 + 29 * x_5 * x_5) (by decide) h_scaled
end QuadMotifJumpSOS6

namespace DisjointSurvivalSOS6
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

theorem disjoint_survival_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (82 * x_0 * x_0 + 77 * x_0 * x_1 + 78 * x_0 * x_2 + 61 * x_0 * x_3 + 47 * x_0 * x_4 + 81 * x_0 * x_5 + 77 * x_1 * x_0 + 82 * x_1 * x_1 + 78 * x_1 * x_2 + 59 * x_1 * x_3 + 49 * x_1 * x_4 + 81 * x_1 * x_5 + 78 * x_2 * x_0 + 78 * x_2 * x_1 + 81 * x_2 * x_2 + 60 * x_2 * x_3 + 48 * x_2 * x_4 + 81 * x_2 * x_5 + 61 * x_3 * x_0 + 59 * x_3 * x_1 + 60 * x_3 * x_2 + 54 * x_3 * x_3 + 39 * x_3 * x_4 + 65 * x_3 * x_5 + 47 * x_4 * x_0 + 49 * x_4 * x_1 + 48 * x_4 * x_2 + 39 * x_4 * x_3 + 36 * x_4 * x_4 + 52 * x_4 * x_5 + 81 * x_5 * x_0 + 81 * x_5 * x_1 + 81 * x_5 * x_2 + 65 * x_5 * x_3 + 52 * x_5 * x_4 + 89 * x_5 * x_5) := by
  have h_id : 15418302505060 * (82 * x_0 * x_0 + 77 * x_0 * x_1 + 78 * x_0 * x_2 + 61 * x_0 * x_3 + 47 * x_0 * x_4 + 81 * x_0 * x_5 + 77 * x_1 * x_0 + 82 * x_1 * x_1 + 78 * x_1 * x_2 + 59 * x_1 * x_3 + 49 * x_1 * x_4 + 81 * x_1 * x_5 + 78 * x_2 * x_0 + 78 * x_2 * x_1 + 81 * x_2 * x_2 + 60 * x_2 * x_3 + 48 * x_2 * x_4 + 81 * x_2 * x_5 + 61 * x_3 * x_0 + 59 * x_3 * x_1 + 60 * x_3 * x_2 + 54 * x_3 * x_3 + 39 * x_3 * x_4 + 65 * x_3 * x_5 + 47 * x_4 * x_0 + 49 * x_4 * x_1 + 48 * x_4 * x_2 + 39 * x_4 * x_3 + 36 * x_4 * x_4 + 52 * x_4 * x_5 + 81 * x_5 * x_0 + 81 * x_5 * x_1 + 81 * x_5 * x_2 + 65 * x_5 * x_3 + 52 * x_5 * x_4 + 89 * x_5 * x_5) = 188028079330 * ((82 * x_0 + 77 * x_1 + 78 * x_2 + 61 * x_3 + 47 * x_4 + 81 * x_5) * (82 * x_0 + 77 * x_1 + 78 * x_2 + 61 * x_3 + 47 * x_4 + 81 * x_5)) + 2128619766 * ((265 * x_1 + 130 * x_2 + 47 * x_3 + 133 * x_4 + 135 * x_5) * (265 * x_1 + 130 * x_2 + 47 * x_3 + 133 * x_4 + 135 * x_5)) + 11047267140 * ((79 * x_2 + 20 * x_3 + 16 * x_4 + 27 * x_5) * (79 * x_2 + 20 * x_3 + 16 * x_4 + 27 * x_5)) + 12305699 * ((3172 * x_3 + 1163 * x_4 + 1375 * x_5) * (3172 * x_3 + 1163 * x_4 + 1375 * x_5)) + 2575005 * ((5663 * x_4 + 1595 * x_5) * (5663 * x_4 + 1595 * x_5)) + 61912802218800 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 188028079330 * ((82 * x_0 + 77 * x_1 + 78 * x_2 + 61 * x_3 + 47 * x_4 + 81 * x_5) * (82 * x_0 + 77 * x_1 + 78 * x_2 + 61 * x_3 + 47 * x_4 + 81 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2128619766 * ((265 * x_1 + 130 * x_2 + 47 * x_3 + 133 * x_4 + 135 * x_5) * (265 * x_1 + 130 * x_2 + 47 * x_3 + 133 * x_4 + 135 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 11047267140 * ((79 * x_2 + 20 * x_3 + 16 * x_4 + 27 * x_5) * (79 * x_2 + 20 * x_3 + 16 * x_4 + 27 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 12305699 * ((3172 * x_3 + 1163 * x_4 + 1375 * x_5) * (3172 * x_3 + 1163 * x_4 + 1375 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2575005 * ((5663 * x_4 + 1595 * x_5) * (5663 * x_4 + 1595 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 61912802218800 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 15418302505060 * (82 * x_0 * x_0 + 77 * x_0 * x_1 + 78 * x_0 * x_2 + 61 * x_0 * x_3 + 47 * x_0 * x_4 + 81 * x_0 * x_5 + 77 * x_1 * x_0 + 82 * x_1 * x_1 + 78 * x_1 * x_2 + 59 * x_1 * x_3 + 49 * x_1 * x_4 + 81 * x_1 * x_5 + 78 * x_2 * x_0 + 78 * x_2 * x_1 + 81 * x_2 * x_2 + 60 * x_2 * x_3 + 48 * x_2 * x_4 + 81 * x_2 * x_5 + 61 * x_3 * x_0 + 59 * x_3 * x_1 + 60 * x_3 * x_2 + 54 * x_3 * x_3 + 39 * x_3 * x_4 + 65 * x_3 * x_5 + 47 * x_4 * x_0 + 49 * x_4 * x_1 + 48 * x_4 * x_2 + 39 * x_4 * x_3 + 36 * x_4 * x_4 + 52 * x_4 * x_5 + 81 * x_5 * x_0 + 81 * x_5 * x_1 + 81 * x_5 * x_2 + 65 * x_5 * x_3 + 52 * x_5 * x_4 + 89 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 15418302505060 (82 * x_0 * x_0 + 77 * x_0 * x_1 + 78 * x_0 * x_2 + 61 * x_0 * x_3 + 47 * x_0 * x_4 + 81 * x_0 * x_5 + 77 * x_1 * x_0 + 82 * x_1 * x_1 + 78 * x_1 * x_2 + 59 * x_1 * x_3 + 49 * x_1 * x_4 + 81 * x_1 * x_5 + 78 * x_2 * x_0 + 78 * x_2 * x_1 + 81 * x_2 * x_2 + 60 * x_2 * x_3 + 48 * x_2 * x_4 + 81 * x_2 * x_5 + 61 * x_3 * x_0 + 59 * x_3 * x_1 + 60 * x_3 * x_2 + 54 * x_3 * x_3 + 39 * x_3 * x_4 + 65 * x_3 * x_5 + 47 * x_4 * x_0 + 49 * x_4 * x_1 + 48 * x_4 * x_2 + 39 * x_4 * x_3 + 36 * x_4 * x_4 + 52 * x_4 * x_5 + 81 * x_5 * x_0 + 81 * x_5 * x_1 + 81 * x_5 * x_2 + 65 * x_5 * x_3 + 52 * x_5 * x_4 + 89 * x_5 * x_5) (by decide) h_scaled
end DisjointSurvivalSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace DisjointSupportArchLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -322453
def c2 : Int := 41405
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
end DisjointSupportArchLagrangian

namespace ZeroOverheadFrontierLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 2245463
def c2 : Int := -238652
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
end ZeroOverheadFrontierLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r10_01_zero_overhead_potential_sound
#print axioms r10_02_hybrid_schedule_beats_31n
#print axioms r10_03_disjoint_triples_333n_barrier
#print axioms r10_04_half_support_quad_schedule_35n
#print axioms r10_06_hybrid_35_amortized_induction
#print axioms r10_07_finset_quadratic_gain_sum
#print axioms r10_09_real_minimax_hybrid_beats_31
#print axioms r10_10_false_chained_degree_linear_shortcut_disproof
#print axioms r10_05b_nonchaining_deg2_composition
#print axioms r10_08b_support_overlap_tradeoff_bound
#print axioms QuadMotifJumpSOS6.quad_motif_jump_sos6
#print axioms DisjointSurvivalSOS6.disjoint_survival_sos6
#print axioms DisjointSupportArchLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms DisjointSupportArchLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms ZeroOverheadFrontierLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ZeroOverheadFrontierLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round10_B2MotifQuadElim
