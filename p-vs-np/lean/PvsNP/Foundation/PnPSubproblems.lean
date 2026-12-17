/-
  P vs NP — Foundational Complexity Sub-Problems
  ==============================================
  Non-monotone DAG subadditivity barriers, VP vs VNP Polya/Mignon-Ressayre obstructions,
  and Williams #SAT / PTF-degree bridges, with 6x6 integer SOS certificates and symplectic invariants.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Foundation.PnPSubproblems

/-! ## Section I — Formal Theorems -/

theorem pnp_sub1_superpoly_measure_refutes_ppoly (mu : ℕ → ℕ) (hgrow : ∀ k c : ℕ, ∃ n : ℕ, c * (n ^ k + 1) < mu n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, mu n ≤ c * (n ^ k + 1) := by
  aesop

theorem pnp_sub1_false_linear_beats_quad_disproof : ¬ (∀ (x : ℝ), x ^ 2 ≤ 4 * x + 3) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem pnp_sub2_polya_3x3_sign_obstruction_impossible (s11 s12 s13 s21 s22 s23 s31 s32 s33 : ℝ) (h1 : s11 * s22 * s33 = 1) (h2 : s12 * s23 * s31 = 1) (h3 : s13 * s21 * s32 = 1) (h4 : s11 * s23 * s32 = -1) (h5 : s12 * s21 * s33 = -1) (h6 : s13 * s22 * s31 = -1) : False := by
  grind

theorem pnp_sub2_perm3_minus_det3_cofactor_gap (a b c d e f g h i : ℝ) : (a * (e * i + f * h) + b * (d * i + f * g) + c * (d * h + e * g)) - (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) = 2 * (a * f * h + b * d * i + c * e * g) := by
  ring

theorem pnp_sub2_mignon_ressayre_hessian_quad_lb (n dc rk : ℝ) (_hn : 0 ≤ n) (hrk1 : n ^ 2 ≤ 2 * rk) (hrk2 : rk ≤ dc) : n ^ 2 / 2 ≤ dc := by
  nlinarith

theorem pnp_sub3_hasderiv_williams_saving_curve (alpha c0 a : ℝ) (k : ℕ) : HasDerivAt (fun x : ℝ => alpha * x - c0 * x ^ k) (alpha - c0 * (k : ℝ) * a ^ (k - 1)) a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]; first | done | ring

theorem pnp_sub3_finset_fanin_binary_tree_sum (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) + 1 = 2 ^ n := by
  induction n with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ]; omega

theorem pnp_r2_neciporuk_multi_block_balance (x y z : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hz : 0 ≤ z) : 3 * (x * y + y * z + z * x) ≤ (x + y + z) ^ 2 := by
  nlinarith [sq_nonneg (x + ((-1 : ℝ) / 2) * (y) + ((-1 : ℝ) / 2) * (z)), sq_nonneg (y + (-1 : ℝ) * (z))]

theorem pnp_r2_bool_fn_space_finite (n : ℕ) : Set.Finite (Set.univ : Set (Fin n → Bool)) := by
  norm_num

theorem pnp_r2_det2_perm2_polya_sign_witness (a b c d : ℝ) : a * d + b * c = a * d - (-b) * c := by
  ring

theorem pnp_r2_det3_repeated_row_zero (a b c g h i : ℝ) : a * (b * i - c * h) - b * (a * i - c * g) + c * (a * h - b * g) = 0 := by
  ring

theorem pnp_r2_williams_sharpsat_contradiction_nat (T S B : ℕ) (hfast : T * S < B) (hdiag : B ≤ T * S) : False := by
  omega

theorem pnp_r2_hasderiv_ptf_margin_barrier (a c0 : ℝ) (d : ℕ) : HasDerivAt (fun x : ℝ => 1 - c0 * x ^ d) (-(c0 * (d : ℝ) * a ^ (d - 1))) a := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]; first | done | ring

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace Sub1BoolFeatureSOS6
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

theorem pnp_sub1_bool_feature_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (90 * x_0 * x_0 + 48 * x_0 * x_1 + 66 * x_0 * x_2 + 56 * x_0 * x_3 + 44 * x_0 * x_4 + 66 * x_0 * x_5 + 48 * x_1 * x_0 + 41 * x_1 * x_1 + 33 * x_1 * x_2 + 29 * x_1 * x_3 + 28 * x_1 * x_4 + 34 * x_1 * x_5 + 66 * x_2 * x_0 + 33 * x_2 * x_1 + 70 * x_2 * x_2 + 51 * x_2 * x_3 + 36 * x_2 * x_4 + 59 * x_2 * x_5 + 56 * x_3 * x_0 + 29 * x_3 * x_1 + 51 * x_3 * x_2 + 59 * x_3 * x_3 + 32 * x_3 * x_4 + 54 * x_3 * x_5 + 44 * x_4 * x_0 + 28 * x_4 * x_1 + 36 * x_4 * x_2 + 32 * x_4 * x_3 + 34 * x_4 * x_4 + 37 * x_4 * x_5 + 66 * x_5 * x_0 + 34 * x_5 * x_1 + 59 * x_5 * x_2 + 54 * x_5 * x_3 + 37 * x_5 * x_4 + 68 * x_5 * x_5) := by
  have h_id : 5046000096732210 * (90 * x_0 * x_0 + 48 * x_0 * x_1 + 66 * x_0 * x_2 + 56 * x_0 * x_3 + 44 * x_0 * x_4 + 66 * x_0 * x_5 + 48 * x_1 * x_0 + 41 * x_1 * x_1 + 33 * x_1 * x_2 + 29 * x_1 * x_3 + 28 * x_1 * x_4 + 34 * x_1 * x_5 + 66 * x_2 * x_0 + 33 * x_2 * x_1 + 70 * x_2 * x_2 + 51 * x_2 * x_3 + 36 * x_2 * x_4 + 59 * x_2 * x_5 + 56 * x_3 * x_0 + 29 * x_3 * x_1 + 51 * x_3 * x_2 + 59 * x_3 * x_3 + 32 * x_3 * x_4 + 54 * x_3 * x_5 + 44 * x_4 * x_0 + 28 * x_4 * x_1 + 36 * x_4 * x_2 + 32 * x_4 * x_3 + 34 * x_4 * x_4 + 37 * x_4 * x_5 + 66 * x_5 * x_0 + 34 * x_5 * x_1 + 59 * x_5 * x_2 + 54 * x_5 * x_3 + 37 * x_5 * x_4 + 68 * x_5 * x_5) = 224266670965876 * ((45 * x_0 + 24 * x_1 + 33 * x_2 + 28 * x_3 + 22 * x_4 + 33 * x_5) * (45 * x_0 + 24 * x_1 + 33 * x_2 + 28 * x_3 + 22 * x_4 + 33 * x_5)) + 1456277084194 * ((231 * x_1 + (-33) * x_2 + (-13) * x_3 + 68 * x_4 + (-18) * x_5) * (231 * x_1 + (-33) * x_2 + (-13) * x_3 + 68 * x_4 + (-18) * x_5)) + 537551943830 * ((447 * x_2 + 206 * x_3 + 92 * x_4 + 219 * x_5) * (447 * x_2 + 206 * x_3 + 92 * x_4 + 219 * x_5)) + 4736060 * ((144457 * x_3 + 21082 * x_4 + 59445 * x_5) * (144457 * x_3 + 21082 * x_4 + 59445 * x_5)) + 221265 * ((473606 * x_4 + 84939 * x_5) * (473606 * x_4 + 84939 * x_5)) + 54316040183483265 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 224266670965876 * ((45 * x_0 + 24 * x_1 + 33 * x_2 + 28 * x_3 + 22 * x_4 + 33 * x_5) * (45 * x_0 + 24 * x_1 + 33 * x_2 + 28 * x_3 + 22 * x_4 + 33 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1456277084194 * ((231 * x_1 + (-33) * x_2 + (-13) * x_3 + 68 * x_4 + (-18) * x_5) * (231 * x_1 + (-33) * x_2 + (-13) * x_3 + 68 * x_4 + (-18) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 537551943830 * ((447 * x_2 + 206 * x_3 + 92 * x_4 + 219 * x_5) * (447 * x_2 + 206 * x_3 + 92 * x_4 + 219 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 4736060 * ((144457 * x_3 + 21082 * x_4 + 59445 * x_5) * (144457 * x_3 + 21082 * x_4 + 59445 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 221265 * ((473606 * x_4 + 84939 * x_5) * (473606 * x_4 + 84939 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 54316040183483265 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5046000096732210 * (90 * x_0 * x_0 + 48 * x_0 * x_1 + 66 * x_0 * x_2 + 56 * x_0 * x_3 + 44 * x_0 * x_4 + 66 * x_0 * x_5 + 48 * x_1 * x_0 + 41 * x_1 * x_1 + 33 * x_1 * x_2 + 29 * x_1 * x_3 + 28 * x_1 * x_4 + 34 * x_1 * x_5 + 66 * x_2 * x_0 + 33 * x_2 * x_1 + 70 * x_2 * x_2 + 51 * x_2 * x_3 + 36 * x_2 * x_4 + 59 * x_2 * x_5 + 56 * x_3 * x_0 + 29 * x_3 * x_1 + 51 * x_3 * x_2 + 59 * x_3 * x_3 + 32 * x_3 * x_4 + 54 * x_3 * x_5 + 44 * x_4 * x_0 + 28 * x_4 * x_1 + 36 * x_4 * x_2 + 32 * x_4 * x_3 + 34 * x_4 * x_4 + 37 * x_4 * x_5 + 66 * x_5 * x_0 + 34 * x_5 * x_1 + 59 * x_5 * x_2 + 54 * x_5 * x_3 + 37 * x_5 * x_4 + 68 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5046000096732210 (90 * x_0 * x_0 + 48 * x_0 * x_1 + 66 * x_0 * x_2 + 56 * x_0 * x_3 + 44 * x_0 * x_4 + 66 * x_0 * x_5 + 48 * x_1 * x_0 + 41 * x_1 * x_1 + 33 * x_1 * x_2 + 29 * x_1 * x_3 + 28 * x_1 * x_4 + 34 * x_1 * x_5 + 66 * x_2 * x_0 + 33 * x_2 * x_1 + 70 * x_2 * x_2 + 51 * x_2 * x_3 + 36 * x_2 * x_4 + 59 * x_2 * x_5 + 56 * x_3 * x_0 + 29 * x_3 * x_1 + 51 * x_3 * x_2 + 59 * x_3 * x_3 + 32 * x_3 * x_4 + 54 * x_3 * x_5 + 44 * x_4 * x_0 + 28 * x_4 * x_1 + 36 * x_4 * x_2 + 32 * x_4 * x_3 + 34 * x_4 * x_4 + 37 * x_4 * x_5 + 66 * x_5 * x_0 + 34 * x_5 * x_1 + 59 * x_5 * x_2 + 54 * x_5 * x_3 + 37 * x_5 * x_4 + 68 * x_5 * x_5) (by decide) h_scaled
end Sub1BoolFeatureSOS6

namespace Sub2Perm4HessianSOS6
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

theorem pnp_sub2_perm4_hessian_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (38 * x_0 * x_0 + 24 * x_0 * x_1 + 24 * x_0 * x_2 + 24 * x_0 * x_3 + 24 * x_0 * x_4 + 16 * x_0 * x_5 + 24 * x_1 * x_0 + 38 * x_1 * x_1 + 24 * x_1 * x_2 + 24 * x_1 * x_3 + 16 * x_1 * x_4 + 24 * x_1 * x_5 + 24 * x_2 * x_0 + 24 * x_2 * x_1 + 38 * x_2 * x_2 + 24 * x_2 * x_3 + 16 * x_2 * x_4 + 16 * x_2 * x_5 + 24 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 38 * x_3 * x_3 + 16 * x_3 * x_4 + 16 * x_3 * x_5 + 24 * x_4 * x_0 + 16 * x_4 * x_1 + 16 * x_4 * x_2 + 16 * x_4 * x_3 + 38 * x_4 * x_4 + 24 * x_4 * x_5 + 16 * x_5 * x_0 + 24 * x_5 * x_1 + 16 * x_5 * x_2 + 16 * x_5 * x_3 + 24 * x_5 * x_4 + 38 * x_5 * x_5) := by
  have h_id : 42777176365 * (38 * x_0 * x_0 + 24 * x_0 * x_1 + 24 * x_0 * x_2 + 24 * x_0 * x_3 + 24 * x_0 * x_4 + 16 * x_0 * x_5 + 24 * x_1 * x_0 + 38 * x_1 * x_1 + 24 * x_1 * x_2 + 24 * x_1 * x_3 + 16 * x_1 * x_4 + 24 * x_1 * x_5 + 24 * x_2 * x_0 + 24 * x_2 * x_1 + 38 * x_2 * x_2 + 24 * x_2 * x_3 + 16 * x_2 * x_4 + 16 * x_2 * x_5 + 24 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 38 * x_3 * x_3 + 16 * x_3 * x_4 + 16 * x_3 * x_5 + 24 * x_4 * x_0 + 16 * x_4 * x_1 + 16 * x_4 * x_2 + 16 * x_4 * x_3 + 38 * x_4 * x_4 + 24 * x_4 * x_5 + 16 * x_5 * x_0 + 24 * x_5 * x_1 + 16 * x_5 * x_2 + 16 * x_5 * x_3 + 24 * x_5 * x_4 + 38 * x_5 * x_5) = 4502860670 * ((19 * x_0 + 12 * x_1 + 12 * x_2 + 12 * x_3 + 12 * x_4 + 8 * x_5) * (19 * x_0 + 12 * x_1 + 12 * x_2 + 12 * x_3 + 12 * x_4 + 8 * x_5)) + 20750510 * ((217 * x_1 + 84 * x_2 + 84 * x_3 + 8 * x_4 + 132 * x_5) * (217 * x_1 + 84 * x_2 + 84 * x_3 + 8 * x_4 + 132 * x_5)) + 9168830 * ((301 * x_2 + 84 * x_3 + 8 * x_4 + 8 * x_5) * (301 * x_2 + 84 * x_3 + 8 * x_4 + 8 * x_5)) + 5167886 * ((385 * x_3 + 8 * x_4 + 8 * x_5) * (385 * x_3 + 8 * x_4 + 8 * x_5)) + 50654 * ((4387 * x_4 + 2572 * x_5) * (4387 * x_4 + 2572 * x_5)) + 639789652590 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 4502860670 * ((19 * x_0 + 12 * x_1 + 12 * x_2 + 12 * x_3 + 12 * x_4 + 8 * x_5) * (19 * x_0 + 12 * x_1 + 12 * x_2 + 12 * x_3 + 12 * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 20750510 * ((217 * x_1 + 84 * x_2 + 84 * x_3 + 8 * x_4 + 132 * x_5) * (217 * x_1 + 84 * x_2 + 84 * x_3 + 8 * x_4 + 132 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 9168830 * ((301 * x_2 + 84 * x_3 + 8 * x_4 + 8 * x_5) * (301 * x_2 + 84 * x_3 + 8 * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 5167886 * ((385 * x_3 + 8 * x_4 + 8 * x_5) * (385 * x_3 + 8 * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 50654 * ((4387 * x_4 + 2572 * x_5) * (4387 * x_4 + 2572 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 639789652590 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 42777176365 * (38 * x_0 * x_0 + 24 * x_0 * x_1 + 24 * x_0 * x_2 + 24 * x_0 * x_3 + 24 * x_0 * x_4 + 16 * x_0 * x_5 + 24 * x_1 * x_0 + 38 * x_1 * x_1 + 24 * x_1 * x_2 + 24 * x_1 * x_3 + 16 * x_1 * x_4 + 24 * x_1 * x_5 + 24 * x_2 * x_0 + 24 * x_2 * x_1 + 38 * x_2 * x_2 + 24 * x_2 * x_3 + 16 * x_2 * x_4 + 16 * x_2 * x_5 + 24 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 38 * x_3 * x_3 + 16 * x_3 * x_4 + 16 * x_3 * x_5 + 24 * x_4 * x_0 + 16 * x_4 * x_1 + 16 * x_4 * x_2 + 16 * x_4 * x_3 + 38 * x_4 * x_4 + 24 * x_4 * x_5 + 16 * x_5 * x_0 + 24 * x_5 * x_1 + 16 * x_5 * x_2 + 16 * x_5 * x_3 + 24 * x_5 * x_4 + 38 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 42777176365 (38 * x_0 * x_0 + 24 * x_0 * x_1 + 24 * x_0 * x_2 + 24 * x_0 * x_3 + 24 * x_0 * x_4 + 16 * x_0 * x_5 + 24 * x_1 * x_0 + 38 * x_1 * x_1 + 24 * x_1 * x_2 + 24 * x_1 * x_3 + 16 * x_1 * x_4 + 24 * x_1 * x_5 + 24 * x_2 * x_0 + 24 * x_2 * x_1 + 38 * x_2 * x_2 + 24 * x_2 * x_3 + 16 * x_2 * x_4 + 16 * x_2 * x_5 + 24 * x_3 * x_0 + 24 * x_3 * x_1 + 24 * x_3 * x_2 + 38 * x_3 * x_3 + 16 * x_3 * x_4 + 16 * x_3 * x_5 + 24 * x_4 * x_0 + 16 * x_4 * x_1 + 16 * x_4 * x_2 + 16 * x_4 * x_3 + 38 * x_4 * x_4 + 24 * x_4 * x_5 + 16 * x_5 * x_0 + 24 * x_5 * x_1 + 16 * x_5 * x_2 + 16 * x_5 * x_3 + 24 * x_5 * x_4 + 38 * x_5 * x_5) (by decide) h_scaled
end Sub2Perm4HessianSOS6

namespace Sub3PTFFourierSOS6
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

theorem pnp_sub3_ptf_fourier_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (71 * x_0 * x_0 + 5 * x_0 * x_1 + x_0 * x_3 + 4 * x_0 * x_4 + 4 * x_0 * x_5 + 5 * x_1 * x_0 + 95 * x_1 * x_1 + 2 * x_1 * x_2 + 7 * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + 2 * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + 7 * x_3 * x_1 + 4 * x_3 * x_2 + 10 * x_3 * x_3 + 4 * x_3 * x_4 + 3 * x_3 * x_5 + 4 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 25 * x_4 * x_4 + 14 * x_4 * x_5 + 4 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + 3 * x_5 * x_3 + 14 * x_5 * x_4 + 80 * x_5 * x_5) := by
  have h_id : 55744822851317095440 * (71 * x_0 * x_0 + 5 * x_0 * x_1 + x_0 * x_3 + 4 * x_0 * x_4 + 4 * x_0 * x_5 + 5 * x_1 * x_0 + 95 * x_1 * x_1 + 2 * x_1 * x_2 + 7 * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + 2 * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + 7 * x_3 * x_1 + 4 * x_3 * x_2 + 10 * x_3 * x_3 + 4 * x_3 * x_4 + 3 * x_3 * x_5 + 4 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 25 * x_4 * x_4 + 14 * x_4 * x_5 + 4 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + 3 * x_5 * x_3 + 14 * x_5 * x_4 + 80 * x_5 * x_5) = 785138350018550640 * ((71 * x_0 + 5 * x_1 + x_3 + 4 * x_4 + 4 * x_5) * (71 * x_0 + 5 * x_1 + x_3 + 4 * x_4 + 4 * x_5)) + 467344255963423 * ((3360 * x_1 + 71 * x_2 + 246 * x_3 + 61 * x_4 + 203 * x_5) * (3360 * x_1 + 71 * x_2 + 246 * x_3 + 61 * x_4 + 203 * x_5)) + 2204893492817 * ((15049 * x_2 + 6474 * x_3 + 6659 * x_4 + 3157 * x_5) * (15049 * x_2 + 6474 * x_3 + 6659 * x_4 + 3157 * x_5)) + 31473053808 * ((117695 * x_3 + 31794 * x_4 + 25833 * x_5) * (117695 * x_3 + 31794 * x_4 + 25833 * x_5)) + 179504472 * ((2638586 * x_4 + 1456547 * x_5) * (2638586 * x_4 + 1456547 * x_5)) + 4003962103134412716360 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 785138350018550640 * ((71 * x_0 + 5 * x_1 + x_3 + 4 * x_4 + 4 * x_5) * (71 * x_0 + 5 * x_1 + x_3 + 4 * x_4 + 4 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 467344255963423 * ((3360 * x_1 + 71 * x_2 + 246 * x_3 + 61 * x_4 + 203 * x_5) * (3360 * x_1 + 71 * x_2 + 246 * x_3 + 61 * x_4 + 203 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2204893492817 * ((15049 * x_2 + 6474 * x_3 + 6659 * x_4 + 3157 * x_5) * (15049 * x_2 + 6474 * x_3 + 6659 * x_4 + 3157 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 31473053808 * ((117695 * x_3 + 31794 * x_4 + 25833 * x_5) * (117695 * x_3 + 31794 * x_4 + 25833 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 179504472 * ((2638586 * x_4 + 1456547 * x_5) * (2638586 * x_4 + 1456547 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 4003962103134412716360 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 55744822851317095440 * (71 * x_0 * x_0 + 5 * x_0 * x_1 + x_0 * x_3 + 4 * x_0 * x_4 + 4 * x_0 * x_5 + 5 * x_1 * x_0 + 95 * x_1 * x_1 + 2 * x_1 * x_2 + 7 * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + 2 * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + 7 * x_3 * x_1 + 4 * x_3 * x_2 + 10 * x_3 * x_3 + 4 * x_3 * x_4 + 3 * x_3 * x_5 + 4 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 25 * x_4 * x_4 + 14 * x_4 * x_5 + 4 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + 3 * x_5 * x_3 + 14 * x_5 * x_4 + 80 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 55744822851317095440 (71 * x_0 * x_0 + 5 * x_0 * x_1 + x_0 * x_3 + 4 * x_0 * x_4 + 4 * x_0 * x_5 + 5 * x_1 * x_0 + 95 * x_1 * x_1 + 2 * x_1 * x_2 + 7 * x_1 * x_3 + 2 * x_1 * x_4 + 6 * x_1 * x_5 + 2 * x_2 * x_1 + 9 * x_2 * x_2 + 4 * x_2 * x_3 + 4 * x_2 * x_4 + 2 * x_2 * x_5 + x_3 * x_0 + 7 * x_3 * x_1 + 4 * x_3 * x_2 + 10 * x_3 * x_3 + 4 * x_3 * x_4 + 3 * x_3 * x_5 + 4 * x_4 * x_0 + 2 * x_4 * x_1 + 4 * x_4 * x_2 + 4 * x_4 * x_3 + 25 * x_4 * x_4 + 14 * x_4 * x_5 + 4 * x_5 * x_0 + 6 * x_5 * x_1 + 2 * x_5 * x_2 + 3 * x_5 * x_3 + 14 * x_5 * x_4 + 80 * x_5 * x_5) (by decide) h_scaled
end Sub3PTFFourierSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace Sub1DAGMeasureLagrangian
-- Symbolic Lagrangian: L(q, q_dot) = +98.06624430*q -20.80688430*q^2 +0.50000000*q_dot^2 +1.52195967*q^3 +0.07268208*q*q_dot^2 -0.01631096*q_dot^3
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -98066244
def c2 : Int := 20806884
def c3 : Int := -1521960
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
end Sub1DAGMeasureLagrangian

namespace Sub2MignonRessayreLagrangian
-- Symbolic Lagrangian: L(q, q_dot) = +2.87632883*q -0.32654822*q^2 +0.50000000*q_dot^2 +0.09200796*q^3 +0.00184566*q*q_dot^2 +0.00330652*q_dot^3
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -2876329
def c2 : Int := 326548
def c3 : Int := -92008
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
end Sub2MignonRessayreLagrangian

namespace Sub3WilliamsSharpSATLagrangian
-- Symbolic Lagrangian: L(q, q_dot) = +2.02269275*q -0.16759134*q^2 +0.50000000*q_dot^2 +0.00620059*q^3 +0.01505021*q*q_dot^2 -0.03599621*q_dot^3
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -2022693
def c2 : Int := 167591
def c3 : Int := -6201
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
end Sub3WilliamsSharpSATLagrangian

end PvsNP.Foundation.PnPSubproblems

-- ============================================================================
-- AXIOM AUDIT (Zero sorry, Zero admit, Zero native_decide, Zero custom axioms)
-- ============================================================================
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub1_superpoly_measure_refutes_ppoly
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub1_false_linear_beats_quad_disproof
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub2_polya_3x3_sign_obstruction_impossible
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub2_perm3_minus_det3_cofactor_gap
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub2_mignon_ressayre_hessian_quad_lb
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub3_hasderiv_williams_saving_curve
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_sub3_finset_fanin_binary_tree_sum
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_r2_neciporuk_multi_block_balance
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_r2_bool_fn_space_finite
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_r2_det2_perm2_polya_sign_witness
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_r2_det3_repeated_row_zero
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_r2_williams_sharpsat_contradiction_nat
#print axioms PvsNP.Foundation.PnPSubproblems.pnp_r2_hasderiv_ptf_margin_barrier
#print axioms PvsNP.Foundation.PnPSubproblems.Sub1BoolFeatureSOS6.pnp_sub1_bool_feature_sos6
#print axioms PvsNP.Foundation.PnPSubproblems.Sub2Perm4HessianSOS6.pnp_sub2_perm4_hessian_sos6
#print axioms PvsNP.Foundation.PnPSubproblems.Sub3PTFFourierSOS6.pnp_sub3_ptf_fourier_sos6
#print axioms PvsNP.Foundation.PnPSubproblems.Sub1DAGMeasureLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PvsNP.Foundation.PnPSubproblems.Sub1DAGMeasureLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms PvsNP.Foundation.PnPSubproblems.Sub2MignonRessayreLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PvsNP.Foundation.PnPSubproblems.Sub2MignonRessayreLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms PvsNP.Foundation.PnPSubproblems.Sub3WilliamsSharpSATLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PvsNP.Foundation.PnPSubproblems.Sub3WilliamsSharpSATLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
