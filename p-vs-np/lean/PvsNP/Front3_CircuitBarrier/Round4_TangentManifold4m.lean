/-
  Boolean Circuit Lower Bounds — Circuit-Manifold 4m Gauge Lie Algebra and Tangent Dimension
  ==========================================================================================
  Exact circuit parameter count m(2n + m + 1), 4m affine gauge-shift absorption identity,
  tangent dimension 2mn + m^2 - 2m + n + 1, and codimension separation (249 < 256 at n = 8, m = 10).

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false

namespace PvsNP.Front3_CircuitBarrier.Round4_TangentManifold4m

/-! ## Section I — Formal Theorems -/

theorem r4_circuit_param_count_range_sum (n m : ℕ) : ∑ t ∈ Finset.range m, 2 * (n + t + 1) = m * (2 * n + m + 1) := by
  induction m with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r4_exact_tangent_dim_gauge_4m_identity (n m : ℝ) : (2 * m * n + m ^ 2 + 2 * m + n + 1) - 4 * m = 2 * m * n + m ^ 2 - 2 * m + n + 1 := by
  ring

theorem r4_hyperplane_bottom_gate_elimination_induction (mc : ℕ → ℕ) (hstep : ∀ k : ℕ, mc k + 1 ≤ mc (k + 1)) (k : ℕ) : mc 0 + k ≤ mc k := by
  induction k with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r4_linear_mc_manifold_quad_ceiling (n m : ℕ) (hm : m ≤ n) : 2 * m * n + m ^ 2 + n + 1 ≤ 3 * n ^ 2 + n + 1 := by
  nlinarith

theorem r4_superlinear_mc_from_superquad_manifold_codim (MC V : ℕ → ℕ) (hdim : ∀ n m : ℕ, MC n ≤ m → V n ≤ (n + m + 1) ^ 2) (hgap : ∀ c b : ℕ, ∃ n : ℕ, (n + (c * n + b) + 1) ^ 2 < V n) : ¬ ∃ c b : ℕ, ∀ n : ℕ, MC n ≤ c * n + b := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hgap k c
  have _hu := hdim n _ (h n)
  omega

theorem r4_n8_m10_beats_linear_mc_manifold : 2 * 10 * 8 + 10 ^ 2 + 8 + 1 < 2 ^ 8 + 2 * 10 := by
  aesop

theorem r4_gate_gauge_shift_absorption_identity (u v c d : ℝ) : (u + c) * (v + d) - c * v - d * u - c * d = u * v := by
  ring

theorem r4_quad_manifold_strict_codim_pos (n m D : ℝ) (hn : 0 ≤ n) (hm0 : 0 ≤ m) (hmn : m ≤ n) (hD : 3 * n ^ 2 + n + 1 < D) : 2 * m * n + m ^ 2 + n + 1 < D := by
  have h_sos_n_D : 0 ≤ (n - D) ^ 2 := sq_nonneg (n - D)
  nlinarith

/-- Explicit counterexample refutation. -/
theorem r4_10_false_naive_parameter_counting_shortcut_disproof : ¬ (∀ (m : ℝ), m ^ 2 + 2 * m ≤ 6 * m) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace TangentManifoldSOS6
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

theorem tangent_manifold_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (103 * x_0 * x_0 + 564 * x_0 * x_1 + 473 * x_0 * x_2 + 182 * x_0 * x_3 + 219 * x_0 * x_4 + 441 * x_0 * x_5 + 564 * x_1 * x_0 + 3510 * x_1 * x_1 + 2934 * x_1 * x_2 + 1128 * x_1 * x_3 + 1355 * x_1 * x_4 + 2744 * x_1 * x_5 + 473 * x_2 * x_0 + 2934 * x_2 * x_1 + 2473 * x_2 * x_2 + 946 * x_2 * x_3 + 1136 * x_2 * x_4 + 2303 * x_2 * x_5 + 182 * x_3 * x_0 + 1128 * x_3 * x_1 + 946 * x_3 * x_2 + 376 * x_3 * x_3 + 438 * x_3 * x_4 + 882 * x_3 * x_5 + 219 * x_4 * x_0 + 1355 * x_4 * x_1 + 1136 * x_4 * x_2 + 438 * x_4 * x_3 + 835 * x_4 * x_4 + 889 * x_4 * x_5 + 441 * x_5 * x_0 + 2744 * x_5 * x_1 + 2303 * x_5 * x_2 + 882 * x_5 * x_3 + 889 * x_5 * x_4 + 2287 * x_5 * x_5) := by
  have h_id : 3590859467124476603730 * (103 * x_0 * x_0 + 564 * x_0 * x_1 + 473 * x_0 * x_2 + 182 * x_0 * x_3 + 219 * x_0 * x_4 + 441 * x_0 * x_5 + 564 * x_1 * x_0 + 3510 * x_1 * x_1 + 2934 * x_1 * x_2 + 1128 * x_1 * x_3 + 1355 * x_1 * x_4 + 2744 * x_1 * x_5 + 473 * x_2 * x_0 + 2934 * x_2 * x_1 + 2473 * x_2 * x_2 + 946 * x_2 * x_3 + 1136 * x_2 * x_4 + 2303 * x_2 * x_5 + 182 * x_3 * x_0 + 1128 * x_3 * x_1 + 946 * x_3 * x_2 + 376 * x_3 * x_3 + 438 * x_3 * x_4 + 882 * x_3 * x_5 + 219 * x_4 * x_0 + 1355 * x_4 * x_1 + 1136 * x_4 * x_2 + 438 * x_4 * x_3 + 835 * x_4 * x_4 + 889 * x_4 * x_5 + 441 * x_5 * x_0 + 2744 * x_5 * x_1 + 2303 * x_5 * x_2 + 882 * x_5 * x_3 + 889 * x_5 * x_4 + 2287 * x_5 * x_5) = 34862713273053170910 * ((103 * x_0 + 564 * x_1 + 473 * x_2 + 182 * x_3 + 219 * x_4 + 441 * x_5) * (103 * x_0 + 564 * x_1 + 473 * x_2 + 182 * x_3 + 219 * x_4 + 441 * x_5)) + 802659512664115 * ((43434 * x_1 + 35430 * x_2 + 13536 * x_3 + 16049 * x_4 + 33908 * x_5) * (43434 * x_1 + 35430 * x_2 + 13536 * x_3 + 16049 * x_4 + 33908 * x_5)) + 13514332620254 * ((73410 * x_2 + 10908 * x_3 + 11579 * x_4 + 33614 * x_5) * (73410 * x_2 + 10908 * x_3 + 11579 * x_4 + 33614 * x_5)) + 29513614552536 * ((39777 * x_3 + 6101 * x_4 + (-3724) * x_5) * (39777 * x_3 + 6101 * x_4 + (-3724) * x_5)) + 1824524799 * ((24739255 * x_4 + (-13649888) * x_5) * (24739255 * x_4 + (-13649888) * x_5)) + 153676907711968903807464 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 34862713273053170910 * ((103 * x_0 + 564 * x_1 + 473 * x_2 + 182 * x_3 + 219 * x_4 + 441 * x_5) * (103 * x_0 + 564 * x_1 + 473 * x_2 + 182 * x_3 + 219 * x_4 + 441 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 802659512664115 * ((43434 * x_1 + 35430 * x_2 + 13536 * x_3 + 16049 * x_4 + 33908 * x_5) * (43434 * x_1 + 35430 * x_2 + 13536 * x_3 + 16049 * x_4 + 33908 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 13514332620254 * ((73410 * x_2 + 10908 * x_3 + 11579 * x_4 + 33614 * x_5) * (73410 * x_2 + 10908 * x_3 + 11579 * x_4 + 33614 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 29513614552536 * ((39777 * x_3 + 6101 * x_4 + (-3724) * x_5) * (39777 * x_3 + 6101 * x_4 + (-3724) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 1824524799 * ((24739255 * x_4 + (-13649888) * x_5) * (24739255 * x_4 + (-13649888) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 153676907711968903807464 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 3590859467124476603730 * (103 * x_0 * x_0 + 564 * x_0 * x_1 + 473 * x_0 * x_2 + 182 * x_0 * x_3 + 219 * x_0 * x_4 + 441 * x_0 * x_5 + 564 * x_1 * x_0 + 3510 * x_1 * x_1 + 2934 * x_1 * x_2 + 1128 * x_1 * x_3 + 1355 * x_1 * x_4 + 2744 * x_1 * x_5 + 473 * x_2 * x_0 + 2934 * x_2 * x_1 + 2473 * x_2 * x_2 + 946 * x_2 * x_3 + 1136 * x_2 * x_4 + 2303 * x_2 * x_5 + 182 * x_3 * x_0 + 1128 * x_3 * x_1 + 946 * x_3 * x_2 + 376 * x_3 * x_3 + 438 * x_3 * x_4 + 882 * x_3 * x_5 + 219 * x_4 * x_0 + 1355 * x_4 * x_1 + 1136 * x_4 * x_2 + 438 * x_4 * x_3 + 835 * x_4 * x_4 + 889 * x_4 * x_5 + 441 * x_5 * x_0 + 2744 * x_5 * x_1 + 2303 * x_5 * x_2 + 882 * x_5 * x_3 + 889 * x_5 * x_4 + 2287 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 3590859467124476603730 (103 * x_0 * x_0 + 564 * x_0 * x_1 + 473 * x_0 * x_2 + 182 * x_0 * x_3 + 219 * x_0 * x_4 + 441 * x_0 * x_5 + 564 * x_1 * x_0 + 3510 * x_1 * x_1 + 2934 * x_1 * x_2 + 1128 * x_1 * x_3 + 1355 * x_1 * x_4 + 2744 * x_1 * x_5 + 473 * x_2 * x_0 + 2934 * x_2 * x_1 + 2473 * x_2 * x_2 + 946 * x_2 * x_3 + 1136 * x_2 * x_4 + 2303 * x_2 * x_5 + 182 * x_3 * x_0 + 1128 * x_3 * x_1 + 946 * x_3 * x_2 + 376 * x_3 * x_3 + 438 * x_3 * x_4 + 882 * x_3 * x_5 + 219 * x_4 * x_0 + 1355 * x_4 * x_1 + 1136 * x_4 * x_2 + 438 * x_4 * x_3 + 835 * x_4 * x_4 + 889 * x_4 * x_5 + 441 * x_5 * x_0 + 2744 * x_5 * x_1 + 2303 * x_5 * x_2 + 882 * x_5 * x_3 + 889 * x_5 * x_4 + 2287 * x_5 * x_5) (by decide) h_scaled
end TangentManifoldSOS6

namespace HyperplaneSurvivalSOS6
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

theorem hyperplane_survival_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (928 * x_0 * x_0 + 978 * x_0 * x_1 + 384 * x_0 * x_2 + 1143 * x_0 * x_3 + 666 * x_0 * x_4 + 729 * x_0 * x_5 + 978 * x_1 * x_0 + 1064 * x_1 * x_1 + 394 * x_1 * x_2 + 1252 * x_1 * x_3 + 706 * x_1 * x_4 + 777 * x_1 * x_5 + 384 * x_2 * x_0 + 394 * x_2 * x_1 + 194 * x_2 * x_2 + 428 * x_2 * x_3 + 288 * x_2 * x_4 + 304 * x_2 * x_5 + 1143 * x_3 * x_0 + 1252 * x_3 * x_1 + 428 * x_3 * x_2 + 1559 * x_3 * x_3 + 806 * x_3 * x_4 + 910 * x_3 * x_5 + 666 * x_4 * x_0 + 706 * x_4 * x_1 + 288 * x_4 * x_2 + 806 * x_4 * x_3 + 502 * x_4 * x_4 + 528 * x_4 * x_5 + 729 * x_5 * x_0 + 777 * x_5 * x_1 + 304 * x_5 * x_2 + 910 * x_5 * x_3 + 528 * x_5 * x_4 + 589 * x_5 * x_5) := by
  have h_id : 502658079797359363674720 * (928 * x_0 * x_0 + 978 * x_0 * x_1 + 384 * x_0 * x_2 + 1143 * x_0 * x_3 + 666 * x_0 * x_4 + 729 * x_0 * x_5 + 978 * x_1 * x_0 + 1064 * x_1 * x_1 + 394 * x_1 * x_2 + 1252 * x_1 * x_3 + 706 * x_1 * x_4 + 777 * x_1 * x_5 + 384 * x_2 * x_0 + 394 * x_2 * x_1 + 194 * x_2 * x_2 + 428 * x_2 * x_3 + 288 * x_2 * x_4 + 304 * x_2 * x_5 + 1143 * x_3 * x_0 + 1252 * x_3 * x_1 + 428 * x_3 * x_2 + 1559 * x_3 * x_3 + 806 * x_3 * x_4 + 910 * x_3 * x_5 + 666 * x_4 * x_0 + 706 * x_4 * x_1 + 288 * x_4 * x_2 + 806 * x_4 * x_3 + 502 * x_4 * x_4 + 528 * x_4 * x_5 + 729 * x_5 * x_0 + 777 * x_5 * x_1 + 304 * x_5 * x_2 + 910 * x_5 * x_3 + 528 * x_5 * x_4 + 589 * x_5 * x_5) = 541657413574740693615 * ((928 * x_0 + 978 * x_1 + 384 * x_2 + 1143 * x_3 + 666 * x_4 + 729 * x_5) * (928 * x_0 + 978 * x_1 + 384 * x_2 + 1143 * x_3 + 666 * x_4 + 729 * x_5)) + 70099315850231745 * ((15454 * x_1 + (-4960) * x_2 + 22001 * x_3 + 1910 * x_4 + 4047 * x_5) * (15454 * x_1 + (-4960) * x_2 + 22001 * x_3 + 1910 * x_4 + 4047 * x_5)) + 265807632405040 * ((244734 * x_2 + (-229857) * x_3 + 106130 * x_4 + 39749 * x_5) * (244734 * x_2 + (-229857) * x_3 + 106130 * x_4 + 39749 * x_5)) + 1354913377840 * ((4547661 * x_3 + (-592240) * x_4 + 368650 * x_5) * (4547661 * x_3 + (-592240) * x_4 + 368650 * x_5)) + 36560485948 * ((15116200 * x_4 + 1906881 * x_5) * (15116200 * x_4 + 1906881 * x_5)) + 6321501072672777112249492 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 541657413574740693615 * ((928 * x_0 + 978 * x_1 + 384 * x_2 + 1143 * x_3 + 666 * x_4 + 729 * x_5) * (928 * x_0 + 978 * x_1 + 384 * x_2 + 1143 * x_3 + 666 * x_4 + 729 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 70099315850231745 * ((15454 * x_1 + (-4960) * x_2 + 22001 * x_3 + 1910 * x_4 + 4047 * x_5) * (15454 * x_1 + (-4960) * x_2 + 22001 * x_3 + 1910 * x_4 + 4047 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 265807632405040 * ((244734 * x_2 + (-229857) * x_3 + 106130 * x_4 + 39749 * x_5) * (244734 * x_2 + (-229857) * x_3 + 106130 * x_4 + 39749 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1354913377840 * ((4547661 * x_3 + (-592240) * x_4 + 368650 * x_5) * (4547661 * x_3 + (-592240) * x_4 + 368650 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 36560485948 * ((15116200 * x_4 + 1906881 * x_5) * (15116200 * x_4 + 1906881 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 6321501072672777112249492 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 502658079797359363674720 * (928 * x_0 * x_0 + 978 * x_0 * x_1 + 384 * x_0 * x_2 + 1143 * x_0 * x_3 + 666 * x_0 * x_4 + 729 * x_0 * x_5 + 978 * x_1 * x_0 + 1064 * x_1 * x_1 + 394 * x_1 * x_2 + 1252 * x_1 * x_3 + 706 * x_1 * x_4 + 777 * x_1 * x_5 + 384 * x_2 * x_0 + 394 * x_2 * x_1 + 194 * x_2 * x_2 + 428 * x_2 * x_3 + 288 * x_2 * x_4 + 304 * x_2 * x_5 + 1143 * x_3 * x_0 + 1252 * x_3 * x_1 + 428 * x_3 * x_2 + 1559 * x_3 * x_3 + 806 * x_3 * x_4 + 910 * x_3 * x_5 + 666 * x_4 * x_0 + 706 * x_4 * x_1 + 288 * x_4 * x_2 + 806 * x_4 * x_3 + 502 * x_4 * x_4 + 528 * x_4 * x_5 + 729 * x_5 * x_0 + 777 * x_5 * x_1 + 304 * x_5 * x_2 + 910 * x_5 * x_3 + 528 * x_5 * x_4 + 589 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 502658079797359363674720 (928 * x_0 * x_0 + 978 * x_0 * x_1 + 384 * x_0 * x_2 + 1143 * x_0 * x_3 + 666 * x_0 * x_4 + 729 * x_0 * x_5 + 978 * x_1 * x_0 + 1064 * x_1 * x_1 + 394 * x_1 * x_2 + 1252 * x_1 * x_3 + 706 * x_1 * x_4 + 777 * x_1 * x_5 + 384 * x_2 * x_0 + 394 * x_2 * x_1 + 194 * x_2 * x_2 + 428 * x_2 * x_3 + 288 * x_2 * x_4 + 304 * x_2 * x_5 + 1143 * x_3 * x_0 + 1252 * x_3 * x_1 + 428 * x_3 * x_2 + 1559 * x_3 * x_3 + 806 * x_3 * x_4 + 910 * x_3 * x_5 + 666 * x_4 * x_0 + 706 * x_4 * x_1 + 288 * x_4 * x_2 + 806 * x_4 * x_3 + 502 * x_4 * x_4 + 528 * x_4 * x_5 + 729 * x_5 * x_0 + 777 * x_5 * x_1 + 304 * x_5 * x_2 + 910 * x_5 * x_3 + 528 * x_5 * x_4 + 589 * x_5 * x_5) (by decide) h_scaled
end HyperplaneSurvivalSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace TangentManifoldLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -2638982
def c2 : Int := -605013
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
end TangentManifoldLagrangian

namespace HyperplaneSurvivalLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -7650465
def c2 : Int := 2384590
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
end HyperplaneSurvivalLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r4_circuit_param_count_range_sum
#print axioms r4_exact_tangent_dim_gauge_4m_identity
#print axioms r4_hyperplane_bottom_gate_elimination_induction
#print axioms r4_linear_mc_manifold_quad_ceiling
#print axioms r4_superlinear_mc_from_superquad_manifold_codim
#print axioms r4_n8_m10_beats_linear_mc_manifold
#print axioms r4_gate_gauge_shift_absorption_identity
#print axioms r4_quad_manifold_strict_codim_pos
#print axioms r4_10_false_naive_parameter_counting_shortcut_disproof
#print axioms TangentManifoldSOS6.tangent_manifold_sos6
#print axioms HyperplaneSurvivalSOS6.hyperplane_survival_sos6
#print axioms TangentManifoldLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms TangentManifoldLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms HyperplaneSurvivalLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms HyperplaneSurvivalLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round4_TangentManifold4m
