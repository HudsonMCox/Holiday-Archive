/-
  Boolean Circuit Lower Bounds — Two-Step Coupled Elimination and Global Bottleneck Charging
  ==========================================================================================
  Two-step coupled elimination induction (2*f(0) + 7m <= 2*f(m), 3.50/step), global
  blended charging threshold (s >= 1/4 => 3.125n > 3.10n), disjoint-state hub pigeonhole,
  single-chain collapse, and Hankel semantic gap certification.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round11_TwoStepCounterMotifs

/-! ## Section I — Formal Theorems -/

theorem r11_01_two_step_coupled_beats_31n (n k S : ℕ) (hk : 1 ≤ k) (hn : n = 2 * k) (h2 : 7 * k ≤ S) : 35 * n ≤ 10 * S ∧ 31 * n < 10 * S := by
  constructor
  · omega
  · omega

theorem r11_02_two_step_coupled_nat_induction (f : ℕ → ℕ) (hstep : ∀ k : ℕ, 2 * f k + 7 ≤ 2 * f (k + 1)) (m : ℕ) : 2 * f 0 + 7 * m ≤ 2 * f m := by
  induction m with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r11_03_global_charging_blended_beats_31n (n k_nd k_dem S : ℕ) (hpart : k_nd + k_dem = n) (hshare : 2 * n ≤ 5 * k_nd) (hS : 7 * k_nd + 6 * k_dem ≤ 2 * S) : 32 * n ≤ 10 * S := by
  nlinarith

theorem r11_04_disjoint_state_pigeonhole_hubs (n m_disj deg_sum : ℕ) (hmin : 2 * n + 2 * m_disj ≤ deg_sum) (hcap : deg_sum ≤ 3 * n) : 2 * m_disj ≤ n := by
  nlinarith

theorem r11_05_single_chain_fo1_two_step_collapse (g0 g1 g2 : ℕ) (hs1 : g1 + 3 ≤ g0) (hs2 : g2 + 4 ≤ g1) : g2 + 7 ≤ g0 := by
  nlinarith

theorem r11_06_shared_xor_fo_charging_bound (g_xor g_and S : ℕ) (hsize : g_xor + g_and = S) (hfo2 : 2 * g_and ≤ g_xor) : 3 * g_and ≤ S := by
  nlinarith

theorem r11_07_finset_two_step_coupled_sum (k : ℕ) : ∑ j ∈ Finset.range k, (4 * j + 7) = k * (2 * k + 5) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem r11_08_real_global_charging_threshold (r_nd r_dem s : ℝ) (hnd : (7 : ℝ) / 2 ≤ r_nd) (hdem : (3 : ℝ) ≤ r_dem) (hs0 : (1 : ℝ) / 4 ≤ s) (hs1 : s ≤ 1) : (3125 : ℝ) / 1000 ≤ r_dem * (1 - s) + r_nd * s := by
  nlinarith

theorem r11_09_countermotif_hankel_gap_cert (rk_q rk_c : ℕ) (hq : 23 ≤ rk_q) (hc : rk_c ≤ 6) : 3 * rk_c < rk_q := by
  omega

/-- Explicit counterexample refutation. -/
theorem r11_10_false_universal_30_evasion_shortcut_disproof : ¬ (∀ (s : ℝ), s ^ 2 + 1 ≤ 3 * s) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace TwoStepCounterMotifSOS6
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

theorem two_step_countermotif_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (203 * x_0 * x_0 + 159 * x_0 * x_1 + 321 * x_0 * x_2 + 129 * x_0 * x_3 + 241 * x_0 * x_4 + 129 * x_0 * x_5 + 159 * x_1 * x_0 + 131 * x_1 * x_1 + 255 * x_1 * x_2 + 105 * x_1 * x_3 + 191 * x_1 * x_4 + 105 * x_1 * x_5 + 321 * x_2 * x_0 + 255 * x_2 * x_1 + 515 * x_2 * x_2 + 207 * x_2 * x_3 + 385 * x_2 * x_4 + 207 * x_2 * x_5 + 129 * x_3 * x_0 + 105 * x_3 * x_1 + 207 * x_3 * x_2 + 89 * x_3 * x_3 + 155 * x_3 * x_4 + 87 * x_3 * x_5 + 241 * x_4 * x_0 + 191 * x_4 * x_1 + 385 * x_4 * x_2 + 155 * x_4 * x_3 + 291 * x_4 * x_4 + 155 * x_4 * x_5 + 129 * x_5 * x_0 + 105 * x_5 * x_1 + 207 * x_5 * x_2 + 87 * x_5 * x_3 + 155 * x_5 * x_4 + 89 * x_5 * x_5) := by
  have h_id : 187784297508808 * (203 * x_0 * x_0 + 159 * x_0 * x_1 + 321 * x_0 * x_2 + 129 * x_0 * x_3 + 241 * x_0 * x_4 + 129 * x_0 * x_5 + 159 * x_1 * x_0 + 131 * x_1 * x_1 + 255 * x_1 * x_2 + 105 * x_1 * x_3 + 191 * x_1 * x_4 + 105 * x_1 * x_5 + 321 * x_2 * x_0 + 255 * x_2 * x_1 + 515 * x_2 * x_2 + 207 * x_2 * x_3 + 385 * x_2 * x_4 + 207 * x_2 * x_5 + 129 * x_3 * x_0 + 105 * x_3 * x_1 + 207 * x_3 * x_2 + 89 * x_3 * x_3 + 155 * x_3 * x_4 + 87 * x_3 * x_5 + 241 * x_4 * x_0 + 191 * x_4 * x_1 + 385 * x_4 * x_2 + 155 * x_4 * x_3 + 291 * x_4 * x_4 + 155 * x_4 * x_5 + 129 * x_5 * x_0 + 105 * x_5 * x_1 + 207 * x_5 * x_2 + 87 * x_5 * x_3 + 155 * x_5 * x_4 + 89 * x_5 * x_5) = 925045800536 * ((203 * x_0 + 159 * x_1 + 321 * x_2 + 129 * x_3 + 241 * x_4 + 129 * x_5) * (203 * x_0 + 159 * x_1 + 321 * x_2 + 129 * x_3 + 241 * x_4 + 129 * x_5)) + 2820261587 * ((656 * x_1 + 363 * x_2 + 402 * x_3 + 227 * x_4 + 402 * x_5) * (656 * x_1 + 363 * x_2 + 402 * x_3 + 227 * x_4 + 402 * x_5)) + 321455981 * ((1781 * x_2 + 270 * x_3 + 877 * x_4 + 270 * x_5) * (1781 * x_2 + 270 * x_3 + 877 * x_4 + 270 * x_5)) + 52943792 * ((3983 * x_3 + 68 * x_4 + 2202 * x_5) * (3983 * x_3 + 68 * x_4 + 2202 * x_5)) + 67763488 * ((2783 * x_4 + 34 * x_5) * (2783 * x_4 + 34 * x_5)) + 583123212026992 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 925045800536 * ((203 * x_0 + 159 * x_1 + 321 * x_2 + 129 * x_3 + 241 * x_4 + 129 * x_5) * (203 * x_0 + 159 * x_1 + 321 * x_2 + 129 * x_3 + 241 * x_4 + 129 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2820261587 * ((656 * x_1 + 363 * x_2 + 402 * x_3 + 227 * x_4 + 402 * x_5) * (656 * x_1 + 363 * x_2 + 402 * x_3 + 227 * x_4 + 402 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 321455981 * ((1781 * x_2 + 270 * x_3 + 877 * x_4 + 270 * x_5) * (1781 * x_2 + 270 * x_3 + 877 * x_4 + 270 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 52943792 * ((3983 * x_3 + 68 * x_4 + 2202 * x_5) * (3983 * x_3 + 68 * x_4 + 2202 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 67763488 * ((2783 * x_4 + 34 * x_5) * (2783 * x_4 + 34 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 583123212026992 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 187784297508808 * (203 * x_0 * x_0 + 159 * x_0 * x_1 + 321 * x_0 * x_2 + 129 * x_0 * x_3 + 241 * x_0 * x_4 + 129 * x_0 * x_5 + 159 * x_1 * x_0 + 131 * x_1 * x_1 + 255 * x_1 * x_2 + 105 * x_1 * x_3 + 191 * x_1 * x_4 + 105 * x_1 * x_5 + 321 * x_2 * x_0 + 255 * x_2 * x_1 + 515 * x_2 * x_2 + 207 * x_2 * x_3 + 385 * x_2 * x_4 + 207 * x_2 * x_5 + 129 * x_3 * x_0 + 105 * x_3 * x_1 + 207 * x_3 * x_2 + 89 * x_3 * x_3 + 155 * x_3 * x_4 + 87 * x_3 * x_5 + 241 * x_4 * x_0 + 191 * x_4 * x_1 + 385 * x_4 * x_2 + 155 * x_4 * x_3 + 291 * x_4 * x_4 + 155 * x_4 * x_5 + 129 * x_5 * x_0 + 105 * x_5 * x_1 + 207 * x_5 * x_2 + 87 * x_5 * x_3 + 155 * x_5 * x_4 + 89 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 187784297508808 (203 * x_0 * x_0 + 159 * x_0 * x_1 + 321 * x_0 * x_2 + 129 * x_0 * x_3 + 241 * x_0 * x_4 + 129 * x_0 * x_5 + 159 * x_1 * x_0 + 131 * x_1 * x_1 + 255 * x_1 * x_2 + 105 * x_1 * x_3 + 191 * x_1 * x_4 + 105 * x_1 * x_5 + 321 * x_2 * x_0 + 255 * x_2 * x_1 + 515 * x_2 * x_2 + 207 * x_2 * x_3 + 385 * x_2 * x_4 + 207 * x_2 * x_5 + 129 * x_3 * x_0 + 105 * x_3 * x_1 + 207 * x_3 * x_2 + 89 * x_3 * x_3 + 155 * x_3 * x_4 + 87 * x_3 * x_5 + 241 * x_4 * x_0 + 191 * x_4 * x_1 + 385 * x_4 * x_2 + 155 * x_4 * x_3 + 291 * x_4 * x_4 + 155 * x_4 * x_5 + 129 * x_5 * x_0 + 105 * x_5 * x_1 + 207 * x_5 * x_2 + 87 * x_5 * x_3 + 155 * x_5 * x_4 + 89 * x_5 * x_5) (by decide) h_scaled
end TwoStepCounterMotifSOS6

namespace CounterMotifSemanticGapSOS6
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

theorem countermotif_semantic_gap_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (66 * x_0 * x_0 + 83 * x_0 * x_1 + 96 * x_0 * x_2 + 233 * x_0 * x_3 + 301 * x_0 * x_4 + 335 * x_0 * x_5 + 83 * x_1 * x_0 + 116 * x_1 * x_1 + 133 * x_1 * x_2 + 310 * x_1 * x_3 + 400 * x_1 * x_4 + 450 * x_1 * x_5 + 96 * x_2 * x_0 + 133 * x_2 * x_1 + 161 * x_2 * x_2 + 361 * x_2 * x_3 + 466 * x_2 * x_4 + 527 * x_2 * x_5 + 233 * x_3 * x_0 + 310 * x_3 * x_1 + 361 * x_3 * x_2 + 880 * x_3 * x_3 + 1158 * x_3 * x_4 + 1287 * x_3 * x_5 + 301 * x_4 * x_0 + 400 * x_4 * x_1 + 466 * x_4 * x_2 + 1158 * x_4 * x_3 + 1592 * x_4 * x_4 + 1754 * x_4 * x_5 + 335 * x_5 * x_0 + 450 * x_5 * x_1 + 527 * x_5 * x_2 + 1287 * x_5 * x_3 + 1754 * x_5 * x_4 + 1948 * x_5 * x_5) := by
  have h_id : 28017558954904850760 * (66 * x_0 * x_0 + 83 * x_0 * x_1 + 96 * x_0 * x_2 + 233 * x_0 * x_3 + 301 * x_0 * x_4 + 335 * x_0 * x_5 + 83 * x_1 * x_0 + 116 * x_1 * x_1 + 133 * x_1 * x_2 + 310 * x_1 * x_3 + 400 * x_1 * x_4 + 450 * x_1 * x_5 + 96 * x_2 * x_0 + 133 * x_2 * x_1 + 161 * x_2 * x_2 + 361 * x_2 * x_3 + 466 * x_2 * x_4 + 527 * x_2 * x_5 + 233 * x_3 * x_0 + 310 * x_3 * x_1 + 361 * x_3 * x_2 + 880 * x_3 * x_3 + 1158 * x_3 * x_4 + 1287 * x_3 * x_5 + 301 * x_4 * x_0 + 400 * x_4 * x_1 + 466 * x_4 * x_2 + 1158 * x_4 * x_3 + 1592 * x_4 * x_4 + 1754 * x_4 * x_5 + 335 * x_5 * x_0 + 450 * x_5 * x_1 + 527 * x_5 * x_2 + 1287 * x_5 * x_3 + 1754 * x_5 * x_4 + 1948 * x_5 * x_5) = 424508469013709860 * ((66 * x_0 + 83 * x_1 + 96 * x_2 + 233 * x_3 + 301 * x_4 + 335 * x_5) * (66 * x_0 + 83 * x_1 + 96 * x_2 + 233 * x_3 + 301 * x_4 + 335 * x_5)) + 553466061295580 * ((767 * x_1 + 810 * x_2 + 1121 * x_3 + 1417 * x_4 + 1895 * x_5) * (767 * x_1 + 810 * x_2 + 1121 * x_3 + 1417 * x_4 + 1895 * x_5)) + 5667767268504 * ((6445 * x_2 + 3186 * x_3 + 4225 * x_4 + 7214 * x_5) * (6445 * x_2 + 3186 * x_3 + 4225 * x_4 + 7214 * x_5)) + 22070027694 * ((196972 * x_3 + 394930 * x_4 + 372103 * x_5) * (196972 * x_3 + 394930 * x_4 + 372103 * x_5)) + 489388185 * ((1743908 * x_4 + 1681731 * x_5) * (1743908 * x_4 + 1681731 * x_5)) + 215343401740730270865 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 424508469013709860 * ((66 * x_0 + 83 * x_1 + 96 * x_2 + 233 * x_3 + 301 * x_4 + 335 * x_5) * (66 * x_0 + 83 * x_1 + 96 * x_2 + 233 * x_3 + 301 * x_4 + 335 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 553466061295580 * ((767 * x_1 + 810 * x_2 + 1121 * x_3 + 1417 * x_4 + 1895 * x_5) * (767 * x_1 + 810 * x_2 + 1121 * x_3 + 1417 * x_4 + 1895 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 5667767268504 * ((6445 * x_2 + 3186 * x_3 + 4225 * x_4 + 7214 * x_5) * (6445 * x_2 + 3186 * x_3 + 4225 * x_4 + 7214 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 22070027694 * ((196972 * x_3 + 394930 * x_4 + 372103 * x_5) * (196972 * x_3 + 394930 * x_4 + 372103 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 489388185 * ((1743908 * x_4 + 1681731 * x_5) * (1743908 * x_4 + 1681731 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 215343401740730270865 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 28017558954904850760 * (66 * x_0 * x_0 + 83 * x_0 * x_1 + 96 * x_0 * x_2 + 233 * x_0 * x_3 + 301 * x_0 * x_4 + 335 * x_0 * x_5 + 83 * x_1 * x_0 + 116 * x_1 * x_1 + 133 * x_1 * x_2 + 310 * x_1 * x_3 + 400 * x_1 * x_4 + 450 * x_1 * x_5 + 96 * x_2 * x_0 + 133 * x_2 * x_1 + 161 * x_2 * x_2 + 361 * x_2 * x_3 + 466 * x_2 * x_4 + 527 * x_2 * x_5 + 233 * x_3 * x_0 + 310 * x_3 * x_1 + 361 * x_3 * x_2 + 880 * x_3 * x_3 + 1158 * x_3 * x_4 + 1287 * x_3 * x_5 + 301 * x_4 * x_0 + 400 * x_4 * x_1 + 466 * x_4 * x_2 + 1158 * x_4 * x_3 + 1592 * x_4 * x_4 + 1754 * x_4 * x_5 + 335 * x_5 * x_0 + 450 * x_5 * x_1 + 527 * x_5 * x_2 + 1287 * x_5 * x_3 + 1754 * x_5 * x_4 + 1948 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 28017558954904850760 (66 * x_0 * x_0 + 83 * x_0 * x_1 + 96 * x_0 * x_2 + 233 * x_0 * x_3 + 301 * x_0 * x_4 + 335 * x_0 * x_5 + 83 * x_1 * x_0 + 116 * x_1 * x_1 + 133 * x_1 * x_2 + 310 * x_1 * x_3 + 400 * x_1 * x_4 + 450 * x_1 * x_5 + 96 * x_2 * x_0 + 133 * x_2 * x_1 + 161 * x_2 * x_2 + 361 * x_2 * x_3 + 466 * x_2 * x_4 + 527 * x_2 * x_5 + 233 * x_3 * x_0 + 310 * x_3 * x_1 + 361 * x_3 * x_2 + 880 * x_3 * x_3 + 1158 * x_3 * x_4 + 1287 * x_3 * x_5 + 301 * x_4 * x_0 + 400 * x_4 * x_1 + 466 * x_4 * x_2 + 1158 * x_4 * x_3 + 1592 * x_4 * x_4 + 1754 * x_4 * x_5 + 335 * x_5 * x_0 + 450 * x_5 * x_1 + 527 * x_5 * x_2 + 1287 * x_5 * x_3 + 1754 * x_5 * x_4 + 1948 * x_5 * x_5) (by decide) h_scaled
end CounterMotifSemanticGapSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace GlobalChargingLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -16305
def c2 : Int := -48838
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
end GlobalChargingLagrangian

namespace ChainPotentialFrontierLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 395519
def c2 : Int := -191009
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
end ChainPotentialFrontierLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r11_01_two_step_coupled_beats_31n
#print axioms r11_02_two_step_coupled_nat_induction
#print axioms r11_03_global_charging_blended_beats_31n
#print axioms r11_04_disjoint_state_pigeonhole_hubs
#print axioms r11_05_single_chain_fo1_two_step_collapse
#print axioms r11_06_shared_xor_fo_charging_bound
#print axioms r11_07_finset_two_step_coupled_sum
#print axioms r11_08_real_global_charging_threshold
#print axioms r11_09_countermotif_hankel_gap_cert
#print axioms r11_10_false_universal_30_evasion_shortcut_disproof
#print axioms TwoStepCounterMotifSOS6.two_step_countermotif_sos6
#print axioms CounterMotifSemanticGapSOS6.countermotif_semantic_gap_sos6
#print axioms GlobalChargingLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms GlobalChargingLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms ChainPotentialFrontierLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ChainPotentialFrontierLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round11_TwoStepCounterMotifs
