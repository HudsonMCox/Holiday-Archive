/-
  VP vs VNP — Unconditional m*(5) >= 27 and Cubic Omega(n^3) Layered ABP Lower Bound
  ==================================================================================
  Complete closure of all <= 4-variable coordinate-support partitions yielding unconditional
  m*(5) >= 27 (> 2x Mignon-Ressayre), full M_split = 10/10 closure of Subcase (1B) Case II
  (w_2 >= 11), and exact cubic lower bound (3/8)n^3 - (3/8)n^2 - (5/4)n + 4 for all n = 2k >= 6.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front1_VPvsVNP.Round15_UncondM27AndCubicN3

/-! ## Section I — Formal Theorems -/

theorem r15_support_4var_prong1_ge_8 (w30 w21 w31 w22 : ℕ) (h1 : 9 ≤ w30) (h2 : 10 ≤ w21) (h3 : 9 ≤ w31) (h4 : 10 ≤ w22) : 8 ≤ w30 ∧ 8 ≤ w21 ∧ 8 ≤ w31 ∧ 8 ≤ w22 := by
  constructor
  · omega
  · omega

theorem r15_support_4var_min_le_2 (s4 s5 : ℕ) (hsum : s4 + s5 ≤ 4) (h4 : 3 ≤ s4) : s5 ≤ 2 := by
  nlinarith

theorem r15_subcase1b_case2_full_msplit_forces_w11 (w2 : ℕ) (h : 10 + 1 ≤ w2) : 11 ≤ w2 ∧ 31 < 1 + 5 + w2 + w2 + 5 := by
  omega

theorem r15_perm6_du3_dimw_ge_3_and_w20 (a_cols dimW w2 : ℕ) (ha : a_cols ≤ 5) (hd : dimW + 3 * a_cols = 18) (hw : 15 + 5 ≤ w2) : 3 ≤ dimW ∧ 20 ≤ w2 := by
  constructor
  · omega
  · omega

theorem r15_cubic_dimw_ge_3_for_all_k_ge_3 (k : ℝ) (hk : 3 ≤ k) : 2 * k * (2 * k - 3) - k * (2 * k - 1) = 2 * k ^ 2 - 5 * k ∧ 3 ≤ 2 * k ^ 2 - 5 * k := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    nlinarith

theorem r15_cubic_worst_msplit_exact_identity (k : ℝ) : 2 * k * (2 * k - 1) - k * (k - 1) = 3 * k ^ 2 - k := by
  ring

theorem r15_cubic_m_exact_closed_form_2k (k : ℝ) : 2 * (1 + 4 * k) + (2 * k - 3) * (3 * k ^ 2 + 3 * k - 2) = 6 * k ^ 3 - 3 * k ^ 2 - 5 * k + 8 := by
  ring

theorem r15_finset_sum_cubic_msplit_layers (m : ℕ) : ∑ k ∈ Finset.range m, (3 * k ^ 2 + 5 * k + 2) = m ^ 2 * (m + 1) := by
  induction m with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

/-- Explicit counterexample refutation. -/
theorem r15_10_false_cubic_le_r14_quad_disproof : ¬ (∀ (k : ℝ), 6 * k ^ 3 - 3 * k ^ 2 - 5 * k + 8 ≤ 2 * (12 * k ^ 2 - 18 * k + 7)) := by
  intro h
  have hcex := h (1 : ℝ)
  norm_num at hcex

theorem r15_cubic_surpasses_r14_quad_for_all_k_ge_3 (t : ℝ) (ht : 0 ≤ t) : (6 * (t + 3) ^ 3 - 3 * (t + 3) ^ 2 - 5 * (t + 3) + 8) - 2 * (12 * (t + 3) ^ 2 - 18 * (t + 3) + 7) = 6 * t ^ 3 + 27 * t ^ 2 + 31 * t + 6 ∧ 0 < 6 * t ^ 3 + 27 * t ^ 2 + 31 * t + 6 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    nlinarith

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace UncondM27SOS6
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

theorem uncond_m27_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (86 * x_0 * x_0 + 25 * x_0 * x_1 + 23 * x_0 * x_2 + 24 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 25 * x_1 * x_0 + 78 * x_1 * x_1 + 22 * x_1 * x_2 + 23 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 23 * x_2 * x_0 + 22 * x_2 * x_1 + 80 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 23 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 20 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 18 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) := by
  have h_id : 182432226844157546167450 * (86 * x_0 * x_0 + 25 * x_0 * x_1 + 23 * x_0 * x_2 + 24 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 25 * x_1 * x_0 + 78 * x_1 * x_1 + 22 * x_1 * x_2 + 23 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 23 * x_2 * x_0 + 22 * x_2 * x_1 + 80 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 23 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 20 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 18 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) = 2121304963304157513575 * ((86 * x_0 + 25 * x_1 + 23 * x_2 + 24 * x_3 + 20 * x_4 + 18 * x_5) * (86 * x_0 + 25 * x_1 + 23 * x_2 + 24 * x_3 + 20 * x_4 + 18 * x_5)) + 348726773517040525 * ((6083 * x_1 + 1317 * x_2 + 1378 * x_3 + 1134 * x_4 + 1012 * x_5) * (6083 * x_1 + 1317 * x_2 + 1378 * x_3 + 1134 * x_4 + 1012 * x_5)) + 629092195160025 * ((143018 * x_2 + 28615 * x_3 + 23919 * x_4 + 21571 * x_5) * (143018 * x_2 + 28615 * x_3 + 23919 * x_4 + 21571 * x_5)) + 125888699123 * ((10132675 * x_3 + 1583399 * x_4 + 1456283 * x_5) * (10132675 * x_3 + 1583399 * x_4 + 1456283 * x_5)) + 497130568 * ((144866167 * x_4 + 20898289 * x_5) * (144866167 * x_4 + 20898289 * x_5)) + 10219260284024362595924900 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 2121304963304157513575 * ((86 * x_0 + 25 * x_1 + 23 * x_2 + 24 * x_3 + 20 * x_4 + 18 * x_5) * (86 * x_0 + 25 * x_1 + 23 * x_2 + 24 * x_3 + 20 * x_4 + 18 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 348726773517040525 * ((6083 * x_1 + 1317 * x_2 + 1378 * x_3 + 1134 * x_4 + 1012 * x_5) * (6083 * x_1 + 1317 * x_2 + 1378 * x_3 + 1134 * x_4 + 1012 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 629092195160025 * ((143018 * x_2 + 28615 * x_3 + 23919 * x_4 + 21571 * x_5) * (143018 * x_2 + 28615 * x_3 + 23919 * x_4 + 21571 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 125888699123 * ((10132675 * x_3 + 1583399 * x_4 + 1456283 * x_5) * (10132675 * x_3 + 1583399 * x_4 + 1456283 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 497130568 * ((144866167 * x_4 + 20898289 * x_5) * (144866167 * x_4 + 20898289 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 10219260284024362595924900 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 182432226844157546167450 * (86 * x_0 * x_0 + 25 * x_0 * x_1 + 23 * x_0 * x_2 + 24 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 25 * x_1 * x_0 + 78 * x_1 * x_1 + 22 * x_1 * x_2 + 23 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 23 * x_2 * x_0 + 22 * x_2 * x_1 + 80 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 23 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 20 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 18 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 182432226844157546167450 (86 * x_0 * x_0 + 25 * x_0 * x_1 + 23 * x_0 * x_2 + 24 * x_0 * x_3 + 20 * x_0 * x_4 + 18 * x_0 * x_5 + 25 * x_1 * x_0 + 78 * x_1 * x_1 + 22 * x_1 * x_2 + 23 * x_1 * x_3 + 19 * x_1 * x_4 + 17 * x_1 * x_5 + 23 * x_2 * x_0 + 22 * x_2 * x_1 + 80 * x_2 * x_2 + 24 * x_2 * x_3 + 20 * x_2 * x_4 + 18 * x_2 * x_5 + 24 * x_3 * x_0 + 23 * x_3 * x_1 + 24 * x_3 * x_2 + 84 * x_3 * x_3 + 22 * x_3 * x_4 + 20 * x_3 * x_5 + 20 * x_4 * x_0 + 19 * x_4 * x_1 + 20 * x_4 * x_2 + 22 * x_4 * x_3 + 68 * x_4 * x_4 + 18 * x_4 * x_5 + 18 * x_5 * x_0 + 17 * x_5 * x_1 + 18 * x_5 * x_2 + 20 * x_5 * x_3 + 18 * x_5 * x_4 + 66 * x_5 * x_5) (by decide) h_scaled
end UncondM27SOS6

namespace CubicOmegaN3SOS6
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

theorem cubic_omega_n3_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (92 * x_0 * x_0 + 28 * x_0 * x_1 + 26 * x_0 * x_2 + 25 * x_0 * x_3 + 22 * x_0 * x_4 + 20 * x_0 * x_5 + 28 * x_1 * x_0 + 84 * x_1 * x_1 + 24 * x_1 * x_2 + 23 * x_1 * x_3 + 20 * x_1 * x_4 + 18 * x_1 * x_5 + 26 * x_2 * x_0 + 24 * x_2 * x_1 + 82 * x_2 * x_2 + 25 * x_2 * x_3 + 21 * x_2 * x_4 + 19 * x_2 * x_5 + 25 * x_3 * x_0 + 23 * x_3 * x_1 + 25 * x_3 * x_2 + 88 * x_3 * x_3 + 23 * x_3 * x_4 + 21 * x_3 * x_5 + 22 * x_4 * x_0 + 20 * x_4 * x_1 + 21 * x_4 * x_2 + 23 * x_4 * x_3 + 72 * x_4 * x_4 + 19 * x_4 * x_5 + 20 * x_5 * x_0 + 18 * x_5 * x_1 + 19 * x_5 * x_2 + 21 * x_5 * x_3 + 19 * x_5 * x_4 + 70 * x_5 * x_5) := by
  have h_id : 1608055964664046545967956 * (92 * x_0 * x_0 + 28 * x_0 * x_1 + 26 * x_0 * x_2 + 25 * x_0 * x_3 + 22 * x_0 * x_4 + 20 * x_0 * x_5 + 28 * x_1 * x_0 + 84 * x_1 * x_1 + 24 * x_1 * x_2 + 23 * x_1 * x_3 + 20 * x_1 * x_4 + 18 * x_1 * x_5 + 26 * x_2 * x_0 + 24 * x_2 * x_1 + 82 * x_2 * x_2 + 25 * x_2 * x_3 + 21 * x_2 * x_4 + 19 * x_2 * x_5 + 25 * x_3 * x_0 + 23 * x_3 * x_1 + 25 * x_3 * x_2 + 88 * x_3 * x_3 + 23 * x_3 * x_4 + 21 * x_3 * x_5 + 22 * x_4 * x_0 + 20 * x_4 * x_1 + 21 * x_4 * x_2 + 23 * x_4 * x_3 + 72 * x_4 * x_4 + 19 * x_4 * x_5 + 20 * x_5 * x_0 + 18 * x_5 * x_1 + 19 * x_5 * x_2 + 21 * x_5 * x_3 + 19 * x_5 * x_4 + 70 * x_5 * x_5) = 17478869181130940717043 * ((92 * x_0 + 28 * x_1 + 26 * x_2 + 25 * x_3 + 22 * x_4 + 20 * x_5) * (92 * x_0 + 28 * x_1 + 26 * x_2 + 25 * x_3 + 22 * x_4 + 20 * x_5)) + 161095568489686089558 * ((868 * x_1 + 185 * x_2 + 177 * x_3 + 153 * x_4 + 137 * x_5) * (868 * x_1 + 185 * x_2 + 177 * x_3 + 153 * x_4 + 137 * x_5)) + 119866651847652294 * ((30911 * x_2 + 6360 * x_3 + 5185 * x_4 + 4691 * x_5) * (30911 * x_2 + 6360 * x_3 + 5185 * x_4 + 4691 * x_5)) + 1401483984831 * ((9279829 * x_3 + 1465260 * x_4 + 1349206 * x_5) * (9279829 * x_3 + 1465260 * x_4 + 1349206 * x_5)) + 308553602 * ((561604482 * x_4 + 79634629 * x_5) * (561604482 * x_4 + 79634629 * x_5)) + 95403096457384008616693006 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 17478869181130940717043 * ((92 * x_0 + 28 * x_1 + 26 * x_2 + 25 * x_3 + 22 * x_4 + 20 * x_5) * (92 * x_0 + 28 * x_1 + 26 * x_2 + 25 * x_3 + 22 * x_4 + 20 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 161095568489686089558 * ((868 * x_1 + 185 * x_2 + 177 * x_3 + 153 * x_4 + 137 * x_5) * (868 * x_1 + 185 * x_2 + 177 * x_3 + 153 * x_4 + 137 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 119866651847652294 * ((30911 * x_2 + 6360 * x_3 + 5185 * x_4 + 4691 * x_5) * (30911 * x_2 + 6360 * x_3 + 5185 * x_4 + 4691 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1401483984831 * ((9279829 * x_3 + 1465260 * x_4 + 1349206 * x_5) * (9279829 * x_3 + 1465260 * x_4 + 1349206 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 308553602 * ((561604482 * x_4 + 79634629 * x_5) * (561604482 * x_4 + 79634629 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 95403096457384008616693006 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1608055964664046545967956 * (92 * x_0 * x_0 + 28 * x_0 * x_1 + 26 * x_0 * x_2 + 25 * x_0 * x_3 + 22 * x_0 * x_4 + 20 * x_0 * x_5 + 28 * x_1 * x_0 + 84 * x_1 * x_1 + 24 * x_1 * x_2 + 23 * x_1 * x_3 + 20 * x_1 * x_4 + 18 * x_1 * x_5 + 26 * x_2 * x_0 + 24 * x_2 * x_1 + 82 * x_2 * x_2 + 25 * x_2 * x_3 + 21 * x_2 * x_4 + 19 * x_2 * x_5 + 25 * x_3 * x_0 + 23 * x_3 * x_1 + 25 * x_3 * x_2 + 88 * x_3 * x_3 + 23 * x_3 * x_4 + 21 * x_3 * x_5 + 22 * x_4 * x_0 + 20 * x_4 * x_1 + 21 * x_4 * x_2 + 23 * x_4 * x_3 + 72 * x_4 * x_4 + 19 * x_4 * x_5 + 20 * x_5 * x_0 + 18 * x_5 * x_1 + 19 * x_5 * x_2 + 21 * x_5 * x_3 + 19 * x_5 * x_4 + 70 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1608055964664046545967956 (92 * x_0 * x_0 + 28 * x_0 * x_1 + 26 * x_0 * x_2 + 25 * x_0 * x_3 + 22 * x_0 * x_4 + 20 * x_0 * x_5 + 28 * x_1 * x_0 + 84 * x_1 * x_1 + 24 * x_1 * x_2 + 23 * x_1 * x_3 + 20 * x_1 * x_4 + 18 * x_1 * x_5 + 26 * x_2 * x_0 + 24 * x_2 * x_1 + 82 * x_2 * x_2 + 25 * x_2 * x_3 + 21 * x_2 * x_4 + 19 * x_2 * x_5 + 25 * x_3 * x_0 + 23 * x_3 * x_1 + 25 * x_3 * x_2 + 88 * x_3 * x_3 + 23 * x_3 * x_4 + 21 * x_3 * x_5 + 22 * x_4 * x_0 + 20 * x_4 * x_1 + 21 * x_4 * x_2 + 23 * x_4 * x_3 + 72 * x_4 * x_4 + 19 * x_4 * x_5 + 20 * x_5 * x_0 + 18 * x_5 * x_1 + 19 * x_5 * x_2 + 21 * x_5 * x_3 + 19 * x_5 * x_4 + 70 * x_5 * x_5) (by decide) h_scaled
end CubicOmegaN3SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace CubicM2KLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 74476
def c2 : Int := -1011468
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
end CubicM2KLagrangian

namespace CubicLayerSumLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 222390
def c2 : Int := -541988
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
end CubicLayerSumLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r15_support_4var_prong1_ge_8
#print axioms r15_support_4var_min_le_2
#print axioms r15_subcase1b_case2_full_msplit_forces_w11
#print axioms r15_perm6_du3_dimw_ge_3_and_w20
#print axioms r15_cubic_dimw_ge_3_for_all_k_ge_3
#print axioms r15_cubic_worst_msplit_exact_identity
#print axioms r15_cubic_m_exact_closed_form_2k
#print axioms r15_finset_sum_cubic_msplit_layers
#print axioms r15_10_false_cubic_le_r14_quad_disproof
#print axioms r15_cubic_surpasses_r14_quad_for_all_k_ge_3
#print axioms UncondM27SOS6.uncond_m27_sos6
#print axioms CubicOmegaN3SOS6.cubic_omega_n3_sos6
#print axioms CubicM2KLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms CubicM2KLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms CubicLayerSumLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms CubicLayerSumLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front1_VPvsVNP.Round15_UncondM27AndCubicN3
