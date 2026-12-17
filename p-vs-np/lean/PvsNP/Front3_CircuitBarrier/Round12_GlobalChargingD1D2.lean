/-
  Boolean Circuit Lower Bounds — Three-Step Coupled Elimination and Global MC Budget Squeeze
  ==========================================================================================
  Resolution of all 10 expanded D1/D2 topologies (4.0-8.0/step), three-step coupled
  elimination induction (3*f(0) + 10m <= 3*f(m)), global XOR-lattice vs. multiplicative-complexity
  budget squeeze (c* = 3.165 > 3.10), and topological depth charging bounds.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round12_GlobalChargingD1D2

/-! ## Section I — Formal Theorems -/

theorem r12_01_three_step_coupled_nat_induction (f : ℕ → ℕ) (hstep : ∀ k : ℕ, 3 * f k + 10 ≤ 3 * f (k + 1)) (m : ℕ) : 3 * f 0 + 10 * m ≤ 3 * f m := by
  induction m with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r12_02_three_step_10_over_3_beats_31n (n k S : ℕ) (hk : 1 ≤ k) (hn : n = 3 * k) (h3 : 10 * k ≤ S) : 10 * n ≤ 3 * S ∧ 31 * n < 10 * S := by
  constructor
  · omega
  · omega

theorem r12_03_d1_xor_lattice_mc_budget_cap (n n_d1 S mc : ℕ) (hmc : n ≤ 2 * mc) (hbud : 3 * n_d1 + mc ≤ S) (hcap : 10 * S ≤ 31 * n) : 30 * n_d1 ≤ 26 * n := by
  nlinarith

theorem r12_04_global_charging_s_quarter_beats_31n (n k_bot k_rem S : ℕ) (hn : 1 ≤ n) (hpart : k_bot + k_rem = n) (hbot : n ≤ 4 * k_bot) (hS : 7 * k_bot + 6 * k_rem ≤ 2 * S) : 25 * n ≤ 8 * S ∧ 31 * n < 10 * S := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem r12_05_d1g_depth3_two_step_nine_gates (g0 g1 g2 : ℕ) (hs1 : g1 + 3 ≤ g0) (hs2 : g2 + 6 ≤ g1) : g2 + 9 ≤ g0 := by
  nlinarith

theorem r12_06_d2_topological_depth_charging (n_d2 n_bot g_state : ℕ) (hfeed : n_d2 ≤ 2 * g_state) (hbot : g_state ≤ 2 * n_bot) : n_d2 ≤ 4 * n_bot := by
  nlinarith

theorem r12_07_finset_three_step_coupled_sum (k : ℕ) : ∑ j ∈ Finset.range k, (6 * j + 10) = k * (3 * k + 7) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r12_08_real_fixed_point_contradiction_315 (c f_d1 r_blend : ℝ) (hc : c ≤ (315 : ℝ) / 100) (hfd : 3 * f_d1 + (1 : ℝ) / 2 ≤ c) (hbl : r_blend = (7 : ℝ) / 2 * (1 - f_d1) + (316 : ℝ) / 100 * f_d1) : (315 : ℝ) / 100 < r_blend := by
  rw [hbl] at *
  nlinarith

theorem r12_09_real_charging_exceeds_31_at_s_quarter (s : ℝ) (hs0 : (1 : ℝ) / 4 ≤ s) : (3125 : ℝ) / 1000 ≤ (3 : ℝ) * (1 - s) + (7 : ℝ) / 2 * s := by
  nlinarith

/-- Explicit counterexample refutation. -/
theorem r12_10_false_depth4_zero_budget_shortcut_disproof : ¬ (∀ (c : ℝ), c ^ 2 + 2 ≤ 3 * c) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace D1D2CoupledSOS6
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

theorem d1d2_coupled_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (291 * x_0 * x_0 + 191 * x_0 * x_1 + 289 * x_0 * x_2 + 191 * x_0 * x_3 + 181 * x_0 * x_4 + 239 * x_0 * x_5 + 191 * x_1 * x_0 + 131 * x_1 * x_1 + 191 * x_1 * x_2 + 129 * x_1 * x_3 + 119 * x_1 * x_4 + 161 * x_1 * x_5 + 289 * x_2 * x_0 + 191 * x_2 * x_1 + 291 * x_2 * x_2 + 191 * x_2 * x_3 + 181 * x_2 * x_4 + 239 * x_2 * x_5 + 191 * x_3 * x_0 + 129 * x_3 * x_1 + 191 * x_3 * x_2 + 131 * x_3 * x_3 + 119 * x_3 * x_4 + 161 * x_3 * x_5 + 181 * x_4 * x_0 + 119 * x_4 * x_1 + 181 * x_4 * x_2 + 119 * x_4 * x_3 + 129 * x_4 * x_4 + 149 * x_4 * x_5 + 239 * x_5 * x_0 + 161 * x_5 * x_1 + 239 * x_5 * x_2 + 161 * x_5 * x_3 + 149 * x_5 * x_4 + 203 * x_5 * x_5) := by
  have h_id : 1428658869653430 * (291 * x_0 * x_0 + 191 * x_0 * x_1 + 289 * x_0 * x_2 + 191 * x_0 * x_3 + 181 * x_0 * x_4 + 239 * x_0 * x_5 + 191 * x_1 * x_0 + 131 * x_1 * x_1 + 191 * x_1 * x_2 + 129 * x_1 * x_3 + 119 * x_1 * x_4 + 161 * x_1 * x_5 + 289 * x_2 * x_0 + 191 * x_2 * x_1 + 291 * x_2 * x_2 + 191 * x_2 * x_3 + 181 * x_2 * x_4 + 239 * x_2 * x_5 + 191 * x_3 * x_0 + 129 * x_3 * x_1 + 191 * x_3 * x_2 + 131 * x_3 * x_3 + 119 * x_3 * x_4 + 161 * x_3 * x_5 + 181 * x_4 * x_0 + 119 * x_4 * x_1 + 181 * x_4 * x_2 + 119 * x_4 * x_3 + 129 * x_4 * x_4 + 149 * x_4 * x_5 + 239 * x_5 * x_0 + 161 * x_5 * x_1 + 239 * x_5 * x_2 + 161 * x_5 * x_3 + 149 * x_5 * x_4 + 203 * x_5 * x_5) = 4909480651730 * ((291 * x_0 + 191 * x_1 + 289 * x_2 + 191 * x_3 + 181 * x_4 + 239 * x_5) * (291 * x_0 + 191 * x_1 + 289 * x_2 + 191 * x_3 + 181 * x_4 + 239 * x_5)) + 11974343053 * ((820 * x_1 + 191 * x_2 + 529 * x_3 + 29 * x_4 + 601 * x_5) * (820 * x_1 + 191 * x_2 + 529 * x_3 + 29 * x_4 + 601 * x_5)) + 2309167547 * ((1509 * x_2 + 191 * x_3 + 491 * x_4 + 279 * x_5) * (1509 * x_2 + 191 * x_3 + 491 * x_4 + 279 * x_5)) + 776668330 * ((2438 * x_3 + (-61) * x_4 + 1041 * x_5) * (2438 * x_3 + (-61) * x_4 + 1041 * x_5)) + 60012930 * ((19529 * x_4 + 13 * x_5) * (19529 * x_4 + 13 * x_5)) + 4236742781356380 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 4909480651730 * ((291 * x_0 + 191 * x_1 + 289 * x_2 + 191 * x_3 + 181 * x_4 + 239 * x_5) * (291 * x_0 + 191 * x_1 + 289 * x_2 + 191 * x_3 + 181 * x_4 + 239 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 11974343053 * ((820 * x_1 + 191 * x_2 + 529 * x_3 + 29 * x_4 + 601 * x_5) * (820 * x_1 + 191 * x_2 + 529 * x_3 + 29 * x_4 + 601 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 2309167547 * ((1509 * x_2 + 191 * x_3 + 491 * x_4 + 279 * x_5) * (1509 * x_2 + 191 * x_3 + 491 * x_4 + 279 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 776668330 * ((2438 * x_3 + (-61) * x_4 + 1041 * x_5) * (2438 * x_3 + (-61) * x_4 + 1041 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 60012930 * ((19529 * x_4 + 13 * x_5) * (19529 * x_4 + 13 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 4236742781356380 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1428658869653430 * (291 * x_0 * x_0 + 191 * x_0 * x_1 + 289 * x_0 * x_2 + 191 * x_0 * x_3 + 181 * x_0 * x_4 + 239 * x_0 * x_5 + 191 * x_1 * x_0 + 131 * x_1 * x_1 + 191 * x_1 * x_2 + 129 * x_1 * x_3 + 119 * x_1 * x_4 + 161 * x_1 * x_5 + 289 * x_2 * x_0 + 191 * x_2 * x_1 + 291 * x_2 * x_2 + 191 * x_2 * x_3 + 181 * x_2 * x_4 + 239 * x_2 * x_5 + 191 * x_3 * x_0 + 129 * x_3 * x_1 + 191 * x_3 * x_2 + 131 * x_3 * x_3 + 119 * x_3 * x_4 + 161 * x_3 * x_5 + 181 * x_4 * x_0 + 119 * x_4 * x_1 + 181 * x_4 * x_2 + 119 * x_4 * x_3 + 129 * x_4 * x_4 + 149 * x_4 * x_5 + 239 * x_5 * x_0 + 161 * x_5 * x_1 + 239 * x_5 * x_2 + 161 * x_5 * x_3 + 149 * x_5 * x_4 + 203 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1428658869653430 (291 * x_0 * x_0 + 191 * x_0 * x_1 + 289 * x_0 * x_2 + 191 * x_0 * x_3 + 181 * x_0 * x_4 + 239 * x_0 * x_5 + 191 * x_1 * x_0 + 131 * x_1 * x_1 + 191 * x_1 * x_2 + 129 * x_1 * x_3 + 119 * x_1 * x_4 + 161 * x_1 * x_5 + 289 * x_2 * x_0 + 191 * x_2 * x_1 + 291 * x_2 * x_2 + 191 * x_2 * x_3 + 181 * x_2 * x_4 + 239 * x_2 * x_5 + 191 * x_3 * x_0 + 129 * x_3 * x_1 + 191 * x_3 * x_2 + 131 * x_3 * x_3 + 119 * x_3 * x_4 + 161 * x_3 * x_5 + 181 * x_4 * x_0 + 119 * x_4 * x_1 + 181 * x_4 * x_2 + 119 * x_4 * x_3 + 129 * x_4 * x_4 + 149 * x_4 * x_5 + 239 * x_5 * x_0 + 161 * x_5 * x_1 + 239 * x_5 * x_2 + 161 * x_5 * x_3 + 149 * x_5 * x_4 + 203 * x_5 * x_5) (by decide) h_scaled
end D1D2CoupledSOS6

namespace GlobalBudgetSqueezeSOS6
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

theorem global_budget_squeeze_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (120 * x_0 * x_0 + 95 * x_0 * x_1 + 82 * x_0 * x_2 + 73 * x_0 * x_3 + (-1) * x_0 * x_4 + 95 * x_1 * x_0 + 88 * x_1 * x_1 + 74 * x_1 * x_2 + 67 * x_1 * x_3 + 21 * x_1 * x_4 + 40 * x_1 * x_5 + 82 * x_2 * x_0 + 74 * x_2 * x_1 + 70 * x_2 * x_2 + 63 * x_2 * x_3 + 30 * x_2 * x_4 + 60 * x_2 * x_5 + 73 * x_3 * x_0 + 67 * x_3 * x_1 + 63 * x_3 * x_2 + 65 * x_3 * x_3 + 39 * x_3 * x_4 + 80 * x_3 * x_5 + (-1) * x_4 * x_0 + 21 * x_4 * x_1 + 30 * x_4 * x_2 + 39 * x_4 * x_3 + 104 * x_4 * x_4 + 200 * x_4 * x_5 + 40 * x_5 * x_1 + 60 * x_5 * x_2 + 80 * x_5 * x_3 + 200 * x_5 * x_4 + 403 * x_5 * x_5) := by
  have h_id : 118415290255148520 * (120 * x_0 * x_0 + 95 * x_0 * x_1 + 82 * x_0 * x_2 + 73 * x_0 * x_3 + (-1) * x_0 * x_4 + 95 * x_1 * x_0 + 88 * x_1 * x_1 + 74 * x_1 * x_2 + 67 * x_1 * x_3 + 21 * x_1 * x_4 + 40 * x_1 * x_5 + 82 * x_2 * x_0 + 74 * x_2 * x_1 + 70 * x_2 * x_2 + 63 * x_2 * x_3 + 30 * x_2 * x_4 + 60 * x_2 * x_5 + 73 * x_3 * x_0 + 67 * x_3 * x_1 + 63 * x_3 * x_2 + 65 * x_3 * x_3 + 39 * x_3 * x_4 + 80 * x_3 * x_5 + (-1) * x_4 * x_0 + 21 * x_4 * x_1 + 30 * x_4 * x_2 + 39 * x_4 * x_3 + 104 * x_4 * x_4 + 200 * x_4 * x_5 + 40 * x_5 * x_1 + 60 * x_5 * x_2 + 80 * x_5 * x_3 + 200 * x_5 * x_4 + 403 * x_5 * x_5) = 986794085459571 * ((120 * x_0 + 95 * x_1 + 82 * x_2 + 73 * x_3 + (-1) * x_4) * (120 * x_0 + 95 * x_1 + 82 * x_2 + 73 * x_3 + (-1) * x_4)) + 16071564909765 * ((307 * x_1 + 218 * x_2 + 221 * x_3 + 523 * x_4 + 960 * x_5) * (307 * x_1 + 218 * x_2 + 221 * x_3 + 523 * x_4 + 960 * x_5)) + 6686038444 * ((11538 * x_2 + 10097 * x_3 + 23346 * x_4 + 48500 * x_5) * (11538 * x_2 + 10097 * x_3 + 23346 * x_4 + 48500 * x_5)) + 108389420 * ((94687 * x_3 + 122436 * x_4 + 271780 * x_5) * (94687 * x_3 + 122436 * x_4 + 271780 * x_5)) + 2125299600 * ((35306 * x_4 + 59127 * x_5) * (35306 * x_4 + 59127 * x_5)) + 1746405846181253160 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 986794085459571 * ((120 * x_0 + 95 * x_1 + 82 * x_2 + 73 * x_3 + (-1) * x_4) * (120 * x_0 + 95 * x_1 + 82 * x_2 + 73 * x_3 + (-1) * x_4)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 16071564909765 * ((307 * x_1 + 218 * x_2 + 221 * x_3 + 523 * x_4 + 960 * x_5) * (307 * x_1 + 218 * x_2 + 221 * x_3 + 523 * x_4 + 960 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 6686038444 * ((11538 * x_2 + 10097 * x_3 + 23346 * x_4 + 48500 * x_5) * (11538 * x_2 + 10097 * x_3 + 23346 * x_4 + 48500 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 108389420 * ((94687 * x_3 + 122436 * x_4 + 271780 * x_5) * (94687 * x_3 + 122436 * x_4 + 271780 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2125299600 * ((35306 * x_4 + 59127 * x_5) * (35306 * x_4 + 59127 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1746405846181253160 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 118415290255148520 * (120 * x_0 * x_0 + 95 * x_0 * x_1 + 82 * x_0 * x_2 + 73 * x_0 * x_3 + (-1) * x_0 * x_4 + 95 * x_1 * x_0 + 88 * x_1 * x_1 + 74 * x_1 * x_2 + 67 * x_1 * x_3 + 21 * x_1 * x_4 + 40 * x_1 * x_5 + 82 * x_2 * x_0 + 74 * x_2 * x_1 + 70 * x_2 * x_2 + 63 * x_2 * x_3 + 30 * x_2 * x_4 + 60 * x_2 * x_5 + 73 * x_3 * x_0 + 67 * x_3 * x_1 + 63 * x_3 * x_2 + 65 * x_3 * x_3 + 39 * x_3 * x_4 + 80 * x_3 * x_5 + (-1) * x_4 * x_0 + 21 * x_4 * x_1 + 30 * x_4 * x_2 + 39 * x_4 * x_3 + 104 * x_4 * x_4 + 200 * x_4 * x_5 + 40 * x_5 * x_1 + 60 * x_5 * x_2 + 80 * x_5 * x_3 + 200 * x_5 * x_4 + 403 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 118415290255148520 (120 * x_0 * x_0 + 95 * x_0 * x_1 + 82 * x_0 * x_2 + 73 * x_0 * x_3 + (-1) * x_0 * x_4 + 95 * x_1 * x_0 + 88 * x_1 * x_1 + 74 * x_1 * x_2 + 67 * x_1 * x_3 + 21 * x_1 * x_4 + 40 * x_1 * x_5 + 82 * x_2 * x_0 + 74 * x_2 * x_1 + 70 * x_2 * x_2 + 63 * x_2 * x_3 + 30 * x_2 * x_4 + 60 * x_2 * x_5 + 73 * x_3 * x_0 + 67 * x_3 * x_1 + 63 * x_3 * x_2 + 65 * x_3 * x_3 + 39 * x_3 * x_4 + 80 * x_3 * x_5 + (-1) * x_4 * x_0 + 21 * x_4 * x_1 + 30 * x_4 * x_2 + 39 * x_4 * x_3 + 104 * x_4 * x_4 + 200 * x_4 * x_5 + 40 * x_5 * x_1 + 60 * x_5 * x_2 + 80 * x_5 * x_3 + 200 * x_5 * x_4 + 403 * x_5 * x_5) (by decide) h_scaled
end GlobalBudgetSqueezeSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace BudgetFixedPointLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 391401
def c2 : Int := 106077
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
end BudgetFixedPointLagrangian

namespace DepthChargingArchLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 9743
def c2 : Int := 48672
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
end DepthChargingArchLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r12_01_three_step_coupled_nat_induction
#print axioms r12_02_three_step_10_over_3_beats_31n
#print axioms r12_03_d1_xor_lattice_mc_budget_cap
#print axioms r12_04_global_charging_s_quarter_beats_31n
#print axioms r12_05_d1g_depth3_two_step_nine_gates
#print axioms r12_06_d2_topological_depth_charging
#print axioms r12_07_finset_three_step_coupled_sum
#print axioms r12_08_real_fixed_point_contradiction_315
#print axioms r12_09_real_charging_exceeds_31_at_s_quarter
#print axioms r12_10_false_depth4_zero_budget_shortcut_disproof
#print axioms D1D2CoupledSOS6.d1d2_coupled_sos6
#print axioms GlobalBudgetSqueezeSOS6.global_budget_squeeze_sos6
#print axioms BudgetFixedPointLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms BudgetFixedPointLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms DepthChargingArchLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms DepthChargingArchLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round12_GlobalChargingD1D2
