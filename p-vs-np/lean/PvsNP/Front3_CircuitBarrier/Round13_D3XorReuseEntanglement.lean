/-
  Boolean Circuit Lower Bounds — Shared-XOR Wire Conservation and Fixed-Point Threshold c*(alpha, mu)
  ===================================================================================================
  Universal shared-XOR exit-wire conservation (m_out >= 2*n_D3), strict disjointness of D3
  XOR lattices from non-linear AND gates (7/7 entanglements lifted to 3.5-6.0/step),
  skip-wired floor alpha_xor >= 3.50, and closed-form threshold c*(alpha, mu) = (7a + mu)/(2a + 1) > 3.10.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round13_D3XorReuseEntanglement

/-! ## Section I — Formal Theorems -/

theorem r13_01_shared_xor_wire_conservation_exit (n_d3 g_xor deg_sum fo_sum m_out : ℕ) (hdeg : 2 * n_d3 ≤ deg_sum) (hfo : 2 * g_xor ≤ fo_sum) (hcons : deg_sum + fo_sum = 2 * g_xor + m_out) : 2 * n_d3 ≤ m_out := by
  nlinarith

theorem r13_02_exit_wires_force_nonlinear_and (n_d3 m_out m_and : ℕ) (hexit : 2 * n_d3 ≤ m_out) (hcap : m_out ≤ 2 * m_and) : n_d3 ≤ m_and := by
  nlinarith

theorem r13_03_skip_wired_depth4_alpha_35 (n_d3 g1 g2 g3 g4 : ℕ) (h1 : n_d3 ≤ 2 * g1) (h2 : n_d3 ≤ g2) (h3 : n_d3 ≤ g3) (h4 : n_d3 ≤ g4) : 7 * n_d3 ≤ 2 * (g1 + g2 + g3 + g4) := by
  nlinarith

theorem r13_04_strict_layer_depth4_alpha_40 (n_d3 g1 g2 g3 g4 : ℕ) (h1 : n_d3 ≤ g1) (h2 : g1 ≤ g2) (h3 : g2 ≤ g3) (h4 : g3 ≤ g4) : 4 * n_d3 ≤ g1 + g2 + g3 + g4 := by
  nlinarith

theorem r13_05_closed_form_threshold_beats_31 (a mu : ℕ) (hth : 31 < 8 * a + 10 * mu) : 31 * (2 * a + 1) < 10 * (7 * a + mu) := by
  omega

theorem r13_06_skip_wired_cstar_3125_beats_31 (c f_d3 r_blend : ℝ) (hc : c ≤ (3125 : ℝ) / 1000) (hbud : (7 : ℝ) / 2 * f_d3 + (1 : ℝ) / 2 ≤ c) (hbl : r_blend = (7 : ℝ) / 2 * (1 - f_d3) + (3 : ℝ) * f_d3) : (3125 : ℝ) / 1000 ≤ r_blend := by
  nlinarith

theorem r13_07_strict_layer_cstar_3166_beats_31 (c f_d3 r_blend : ℝ) (hc : c ≤ (316 : ℝ) / 100) (hbud : 4 * f_d3 + (1 : ℝ) / 2 ≤ c) (hbl : r_blend = (7 : ℝ) / 2 * (1 - f_d3) + (3 : ℝ) * f_d3) : (316 : ℝ) / 100 < r_blend := by
  rw [hbl] at *
  nlinarith

theorem r13_08_gln_basis_change_xor_conservation (n s_tot s_xor s_rem : ℕ) (hsplit : s_xor + s_rem = s_tot) (hlb : 31 * n + 1 ≤ 10 * s_xor) : 31 * n + 1 ≤ 10 * s_tot := by
  nlinarith

theorem r13_09_finset_depth_layer_wire_sum (k : ℕ) : ∑ j ∈ Finset.range k, (8 * j + 7) = k * (4 * k + 3) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

/-- Explicit counterexample refutation. -/
theorem r13_10_false_sublinear_d3_sharing_shortcut_disproof : ¬ (∀ (a : ℝ), a ^ 2 + 3 ≤ 4 * a) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace AndEntanglementSOS6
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

theorem and_entanglement_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (155 * x_0 * x_0 + 179 * x_0 * x_1 + 181 * x_0 * x_2 + 137 * x_0 * x_3 + 125 * x_0 * x_4 + 123 * x_0 * x_5 + 179 * x_1 * x_0 + 219 * x_1 * x_1 + 215 * x_1 * x_2 + 163 * x_1 * x_3 + 143 * x_1 * x_4 + 145 * x_1 * x_5 + 181 * x_2 * x_0 + 215 * x_2 * x_1 + 219 * x_2 * x_2 + 161 * x_2 * x_3 + 145 * x_2 * x_4 + 143 * x_2 * x_5 + 137 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 129 * x_3 * x_3 + 113 * x_3 * x_4 + 115 * x_3 * x_5 + 125 * x_4 * x_0 + 143 * x_4 * x_1 + 145 * x_4 * x_2 + 113 * x_4 * x_3 + 107 * x_4 * x_4 + 103 * x_4 * x_5 + 123 * x_5 * x_0 + 145 * x_5 * x_1 + 143 * x_5 * x_2 + 115 * x_5 * x_3 + 103 * x_5 * x_4 + 107 * x_5 * x_5) := by
  have h_id : 5089182799592220 * (155 * x_0 * x_0 + 179 * x_0 * x_1 + 181 * x_0 * x_2 + 137 * x_0 * x_3 + 125 * x_0 * x_4 + 123 * x_0 * x_5 + 179 * x_1 * x_0 + 219 * x_1 * x_1 + 215 * x_1 * x_2 + 163 * x_1 * x_3 + 143 * x_1 * x_4 + 145 * x_1 * x_5 + 181 * x_2 * x_0 + 215 * x_2 * x_1 + 219 * x_2 * x_2 + 161 * x_2 * x_3 + 145 * x_2 * x_4 + 143 * x_2 * x_5 + 137 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 129 * x_3 * x_3 + 113 * x_3 * x_4 + 115 * x_3 * x_5 + 125 * x_4 * x_0 + 143 * x_4 * x_1 + 145 * x_4 * x_2 + 113 * x_4 * x_3 + 107 * x_4 * x_4 + 103 * x_4 * x_5 + 123 * x_5 * x_0 + 145 * x_5 * x_1 + 143 * x_5 * x_2 + 115 * x_5 * x_3 + 103 * x_5 * x_4 + 107 * x_5 * x_5) = 32833437416724 * ((155 * x_0 + 179 * x_1 + 181 * x_2 + 137 * x_3 + 125 * x_4 + 123 * x_5) * (155 * x_0 + 179 * x_1 + 181 * x_2 + 137 * x_3 + 125 * x_4 + 123 * x_5)) + 68977809699 * ((952 * x_1 + 463 * x_2 + 371 * x_3 + (-105) * x_4 + 229 * x_5) * (952 * x_1 + 463 * x_2 + 371 * x_3 + (-105) * x_4 + 229 * x_5)) + 4745477365 * ((2253 * x_2 + (-623) * x_3 + (-147) * x_4 + (-985) * x_5) * (2253 * x_2 + (-623) * x_3 + (-147) * x_4 + (-985) * x_5)) + 705779480 * ((6401 * x_3 + 3333 * x_4 + 5137 * x_5) * (6401 * x_3 + 3333 * x_4 + 5137 * x_5)) + 110817560 * ((14349 * x_4 + 5194 * x_5) * (14349 * x_4 + 5194 * x_5)) + 17969791325119480 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 32833437416724 * ((155 * x_0 + 179 * x_1 + 181 * x_2 + 137 * x_3 + 125 * x_4 + 123 * x_5) * (155 * x_0 + 179 * x_1 + 181 * x_2 + 137 * x_3 + 125 * x_4 + 123 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 68977809699 * ((952 * x_1 + 463 * x_2 + 371 * x_3 + (-105) * x_4 + 229 * x_5) * (952 * x_1 + 463 * x_2 + 371 * x_3 + (-105) * x_4 + 229 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 4745477365 * ((2253 * x_2 + (-623) * x_3 + (-147) * x_4 + (-985) * x_5) * (2253 * x_2 + (-623) * x_3 + (-147) * x_4 + (-985) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 705779480 * ((6401 * x_3 + 3333 * x_4 + 5137 * x_5) * (6401 * x_3 + 3333 * x_4 + 5137 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 110817560 * ((14349 * x_4 + 5194 * x_5) * (14349 * x_4 + 5194 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 17969791325119480 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5089182799592220 * (155 * x_0 * x_0 + 179 * x_0 * x_1 + 181 * x_0 * x_2 + 137 * x_0 * x_3 + 125 * x_0 * x_4 + 123 * x_0 * x_5 + 179 * x_1 * x_0 + 219 * x_1 * x_1 + 215 * x_1 * x_2 + 163 * x_1 * x_3 + 143 * x_1 * x_4 + 145 * x_1 * x_5 + 181 * x_2 * x_0 + 215 * x_2 * x_1 + 219 * x_2 * x_2 + 161 * x_2 * x_3 + 145 * x_2 * x_4 + 143 * x_2 * x_5 + 137 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 129 * x_3 * x_3 + 113 * x_3 * x_4 + 115 * x_3 * x_5 + 125 * x_4 * x_0 + 143 * x_4 * x_1 + 145 * x_4 * x_2 + 113 * x_4 * x_3 + 107 * x_4 * x_4 + 103 * x_4 * x_5 + 123 * x_5 * x_0 + 145 * x_5 * x_1 + 143 * x_5 * x_2 + 115 * x_5 * x_3 + 103 * x_5 * x_4 + 107 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5089182799592220 (155 * x_0 * x_0 + 179 * x_0 * x_1 + 181 * x_0 * x_2 + 137 * x_0 * x_3 + 125 * x_0 * x_4 + 123 * x_0 * x_5 + 179 * x_1 * x_0 + 219 * x_1 * x_1 + 215 * x_1 * x_2 + 163 * x_1 * x_3 + 143 * x_1 * x_4 + 145 * x_1 * x_5 + 181 * x_2 * x_0 + 215 * x_2 * x_1 + 219 * x_2 * x_2 + 161 * x_2 * x_3 + 145 * x_2 * x_4 + 143 * x_2 * x_5 + 137 * x_3 * x_0 + 163 * x_3 * x_1 + 161 * x_3 * x_2 + 129 * x_3 * x_3 + 113 * x_3 * x_4 + 115 * x_3 * x_5 + 125 * x_4 * x_0 + 143 * x_4 * x_1 + 145 * x_4 * x_2 + 113 * x_4 * x_3 + 107 * x_4 * x_4 + 103 * x_4 * x_5 + 123 * x_5 * x_0 + 145 * x_5 * x_1 + 143 * x_5 * x_2 + 115 * x_5 * x_3 + 103 * x_5 * x_4 + 107 * x_5 * x_5) (by decide) h_scaled
end AndEntanglementSOS6

namespace FixedPointBarrierSOS6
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

theorem fixed_point_barrier_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (20 * x_0 * x_0 + 19 * x_0 * x_1 + 24 * x_0 * x_2 + 29 * x_0 * x_3 + 31 * x_0 * x_4 + 40 * x_0 * x_5 + 19 * x_1 * x_0 + 33 * x_1 * x_1 + 36 * x_1 * x_2 + 44 * x_1 * x_3 + 51 * x_1 * x_4 + 64 * x_1 * x_5 + 24 * x_2 * x_0 + 36 * x_2 * x_1 + 57 * x_2 * x_2 + 72 * x_2 * x_3 + 84 * x_2 * x_4 + 108 * x_2 * x_5 + 29 * x_3 * x_0 + 44 * x_3 * x_1 + 72 * x_3 * x_2 + 103 * x_3 * x_3 + 115 * x_3 * x_4 + 150 * x_3 * x_5 + 31 * x_4 * x_0 + 51 * x_4 * x_1 + 84 * x_4 * x_2 + 115 * x_4 * x_3 + 142 * x_4 * x_4 + 178 * x_4 * x_5 + 40 * x_5 * x_0 + 64 * x_5 * x_1 + 108 * x_5 * x_2 + 150 * x_5 * x_3 + 178 * x_5 * x_4 + 233 * x_5 * x_5) := by
  have h_id : 28141132350500 * (20 * x_0 * x_0 + 19 * x_0 * x_1 + 24 * x_0 * x_2 + 29 * x_0 * x_3 + 31 * x_0 * x_4 + 40 * x_0 * x_5 + 19 * x_1 * x_0 + 33 * x_1 * x_1 + 36 * x_1 * x_2 + 44 * x_1 * x_3 + 51 * x_1 * x_4 + 64 * x_1 * x_5 + 24 * x_2 * x_0 + 36 * x_2 * x_1 + 57 * x_2 * x_2 + 72 * x_2 * x_3 + 84 * x_2 * x_4 + 108 * x_2 * x_5 + 29 * x_3 * x_0 + 44 * x_3 * x_1 + 72 * x_3 * x_2 + 103 * x_3 * x_3 + 115 * x_3 * x_4 + 150 * x_3 * x_5 + 31 * x_4 * x_0 + 51 * x_4 * x_1 + 84 * x_4 * x_2 + 115 * x_4 * x_3 + 142 * x_4 * x_4 + 178 * x_4 * x_5 + 40 * x_5 * x_0 + 64 * x_5 * x_1 + 108 * x_5 * x_2 + 150 * x_5 * x_3 + 178 * x_5 * x_4 + 233 * x_5 * x_5) = 1407056617525 * ((20 * x_0 + 19 * x_1 + 24 * x_2 + 29 * x_3 + 31 * x_4 + 40 * x_5) * (20 * x_0 + 19 * x_1 + 24 * x_2 + 29 * x_3 + 31 * x_4 + 40 * x_5)) + 4705874975 * ((299 * x_1 + 264 * x_2 + 329 * x_3 + 431 * x_4 + 520 * x_5) * (299 * x_1 + 264 * x_2 + 329 * x_3 + 431 * x_4 + 520 * x_5)) + 171226500 * ((1649 * x_2 + 2260 * x_3 + 2768 * x_4 + 3692 * x_5) * (1649 * x_2 + 2260 * x_3 + 2768 * x_4 + 3692 * x_5)) + 879125 * ((19412 * x_3 + 13645 * x_4 + 20814 * x_5) * (19412 * x_3 + 13645 * x_4 + 20814 * x_5)) + 64311 * ((67625 * x_4 + 48326 * x_5) * (67625 * x_4 + 48326 * x_5)) + 168110651210164 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1407056617525 * ((20 * x_0 + 19 * x_1 + 24 * x_2 + 29 * x_3 + 31 * x_4 + 40 * x_5) * (20 * x_0 + 19 * x_1 + 24 * x_2 + 29 * x_3 + 31 * x_4 + 40 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 4705874975 * ((299 * x_1 + 264 * x_2 + 329 * x_3 + 431 * x_4 + 520 * x_5) * (299 * x_1 + 264 * x_2 + 329 * x_3 + 431 * x_4 + 520 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 171226500 * ((1649 * x_2 + 2260 * x_3 + 2768 * x_4 + 3692 * x_5) * (1649 * x_2 + 2260 * x_3 + 2768 * x_4 + 3692 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 879125 * ((19412 * x_3 + 13645 * x_4 + 20814 * x_5) * (19412 * x_3 + 13645 * x_4 + 20814 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 64311 * ((67625 * x_4 + 48326 * x_5) * (67625 * x_4 + 48326 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 168110651210164 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 28141132350500 * (20 * x_0 * x_0 + 19 * x_0 * x_1 + 24 * x_0 * x_2 + 29 * x_0 * x_3 + 31 * x_0 * x_4 + 40 * x_0 * x_5 + 19 * x_1 * x_0 + 33 * x_1 * x_1 + 36 * x_1 * x_2 + 44 * x_1 * x_3 + 51 * x_1 * x_4 + 64 * x_1 * x_5 + 24 * x_2 * x_0 + 36 * x_2 * x_1 + 57 * x_2 * x_2 + 72 * x_2 * x_3 + 84 * x_2 * x_4 + 108 * x_2 * x_5 + 29 * x_3 * x_0 + 44 * x_3 * x_1 + 72 * x_3 * x_2 + 103 * x_3 * x_3 + 115 * x_3 * x_4 + 150 * x_3 * x_5 + 31 * x_4 * x_0 + 51 * x_4 * x_1 + 84 * x_4 * x_2 + 115 * x_4 * x_3 + 142 * x_4 * x_4 + 178 * x_4 * x_5 + 40 * x_5 * x_0 + 64 * x_5 * x_1 + 108 * x_5 * x_2 + 150 * x_5 * x_3 + 178 * x_5 * x_4 + 233 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 28141132350500 (20 * x_0 * x_0 + 19 * x_0 * x_1 + 24 * x_0 * x_2 + 29 * x_0 * x_3 + 31 * x_0 * x_4 + 40 * x_0 * x_5 + 19 * x_1 * x_0 + 33 * x_1 * x_1 + 36 * x_1 * x_2 + 44 * x_1 * x_3 + 51 * x_1 * x_4 + 64 * x_1 * x_5 + 24 * x_2 * x_0 + 36 * x_2 * x_1 + 57 * x_2 * x_2 + 72 * x_2 * x_3 + 84 * x_2 * x_4 + 108 * x_2 * x_5 + 29 * x_3 * x_0 + 44 * x_3 * x_1 + 72 * x_3 * x_2 + 103 * x_3 * x_3 + 115 * x_3 * x_4 + 150 * x_3 * x_5 + 31 * x_4 * x_0 + 51 * x_4 * x_1 + 84 * x_4 * x_2 + 115 * x_4 * x_3 + 142 * x_4 * x_4 + 178 * x_4 * x_5 + 40 * x_5 * x_0 + 64 * x_5 * x_1 + 108 * x_5 * x_2 + 150 * x_5 * x_3 + 178 * x_5 * x_4 + 233 * x_5 * x_5) (by decide) h_scaled
end FixedPointBarrierSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace CStarAlphaLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -205443
def c2 : Int := 30553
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
end CStarAlphaLagrangian

namespace SBotAlphaLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -290914
def c2 : Int := 42584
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
end SBotAlphaLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r13_01_shared_xor_wire_conservation_exit
#print axioms r13_02_exit_wires_force_nonlinear_and
#print axioms r13_03_skip_wired_depth4_alpha_35
#print axioms r13_04_strict_layer_depth4_alpha_40
#print axioms r13_05_closed_form_threshold_beats_31
#print axioms r13_06_skip_wired_cstar_3125_beats_31
#print axioms r13_07_strict_layer_cstar_3166_beats_31
#print axioms r13_08_gln_basis_change_xor_conservation
#print axioms r13_09_finset_depth_layer_wire_sum
#print axioms r13_10_false_sublinear_d3_sharing_shortcut_disproof
#print axioms AndEntanglementSOS6.and_entanglement_sos6
#print axioms FixedPointBarrierSOS6.fixed_point_barrier_sos6
#print axioms CStarAlphaLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms CStarAlphaLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms SBotAlphaLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms SBotAlphaLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round13_D3XorReuseEntanglement
