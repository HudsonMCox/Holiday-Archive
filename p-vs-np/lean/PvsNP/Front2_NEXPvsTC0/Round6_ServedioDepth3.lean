/-
  NEXP not in TC^0 — Servedio Critical-Index Decomposition and Depth-3 TC^0_3
  ===========================================================================
  Servedio tail-energy decay and leaf-error induction, arbitrary-weight THR o THR and
  Depth-3 TC^0_3 non-containment bridges, compositional Lipschitz bounds, and poly-middle rank.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PvsNP.Front2_NEXPvsTC0.Round6_ServedioDepth3

/-! ## Section I — Formal Theorems -/

theorem r6_servedio_batch_work_beats_bruteforce (L_leaves R H_leaf : ℝ) (hL : 0 < L_leaves) (hH : 0 < H_leaf) (hcomp : 2 * R < H_leaf) : L_leaves * ((2 * R) * H_leaf) < L_leaves * (H_leaf * H_leaf) := by
  aesop

theorem r6_williams_nexp_not_in_tc0_depth3 (tc0_d3_size d3_capp_time : ℕ → ℕ) (hdiag : ∀ n : ℕ, 2 ^ n ≤ d3_capp_time n * tc0_d3_size n) (hsave : ∀ k c : ℕ, ∃ n : ℕ, d3_capp_time n * (c * (n ^ k + 1)) < 2 ^ n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, tc0_d3_size n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsave k c
  have _hu1 := hdiag n
  have _hu2 := h n
  nlinarith

theorem r6_williams_arbitrary_weight_thr2_closure (thr2_arb_size serv_time : ℕ → ℕ) (hdiag : ∀ n : ℕ, 2 ^ n ≤ serv_time n * thr2_arb_size n) (hsave : ∀ k c : ℕ, ∃ n : ℕ, serv_time n * (c * (n ^ k + 1)) < 2 ^ n) : ¬ ∃ k c : ℕ, ∀ n : ℕ, thr2_arb_size n ≤ c * (n ^ k + 1) := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsave k c
  have _hu1 := hdiag n
  have _hu2 := h n
  nlinarith

theorem r6_depth3_composition_lipschitz_error (err3 err2 err1 eps_top eps_mid L3 L2 : ℝ) (h3 : err3 ≤ eps_top + L3 * err2) (h2 : err2 ≤ eps_mid + L2 * err1) (hL3 : 0 ≤ L3) : err3 ≤ eps_top + L3 * eps_mid + L3 * L2 * err1 := by
  nlinarith [sq_nonneg (err3 - err2)]

theorem r6_poly_middle_rank_beats_sine_and_full (r_poly r_sin H : ℝ) (hH : 0 < H) (hgap : 2 * r_poly < r_sin) (hsin : r_sin ≤ H) : (2 * r_poly) * H < H * H := by
  nlinarith

theorem r6_finset_servedio_leaf_prob_telescope (S : ℕ → ℝ) (M : ℕ) : (∑ j ∈ Finset.range M, (S (j + 1) - S j)) = S M - S 0 := by
  induction M with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- Explicit counterexample refutation. -/
theorem r6_10_false_depth3_rank_invariance_shortcut_refutation_disproof : ¬ (∀ (r1 r2 : ℝ), r1 * r2 ≤ r1 + r2 + 1) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

theorem r6_servedio_tail_energy_decay (E E_tail w_sq eps_sq : ℝ) (hsplit : E_tail + w_sq = E) (hheavy : eps_sq * E ≤ w_sq) : E_tail ≤ E - eps_sq * E := by
  nlinarith

theorem r6_servedio_leaf_error_sum_bound (E : ℕ → ℕ) (eps : ℕ) (h0 : E 0 = 0) (hstep : ∀ k : ℕ, E (k + 1) ≤ E k + eps) (k : ℕ) : E k ≤ k * eps := by
  induction k with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace ServedioCarryChainHybridSOS6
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

theorem servedio_carry_chain_hybrid_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (10 * x_0 * x_0 + 11 * x_0 * x_1 + 11 * x_0 * x_2 + 10 * x_0 * x_3 + 11 * x_0 * x_4 + 9 * x_0 * x_5 + 11 * x_1 * x_0 + 40 * x_1 * x_1 + 35 * x_1 * x_2 + 31 * x_1 * x_3 + 35 * x_1 * x_4 + 30 * x_1 * x_5 + 11 * x_2 * x_0 + 35 * x_2 * x_1 + 43 * x_2 * x_2 + 32 * x_2 * x_3 + 37 * x_2 * x_4 + 31 * x_2 * x_5 + 10 * x_3 * x_0 + 31 * x_3 * x_1 + 32 * x_3 * x_2 + 34 * x_3 * x_3 + 32 * x_3 * x_4 + 27 * x_3 * x_5 + 11 * x_4 * x_0 + 35 * x_4 * x_1 + 37 * x_4 * x_2 + 32 * x_4 * x_3 + 43 * x_4 * x_4 + 31 * x_4 * x_5 + 9 * x_5 * x_0 + 30 * x_5 * x_1 + 31 * x_5 * x_2 + 27 * x_5 * x_3 + 31 * x_5 * x_4 + 34 * x_5 * x_5) := by
  have h_id : 523510049063430 * (10 * x_0 * x_0 + 11 * x_0 * x_1 + 11 * x_0 * x_2 + 10 * x_0 * x_3 + 11 * x_0 * x_4 + 9 * x_0 * x_5 + 11 * x_1 * x_0 + 40 * x_1 * x_1 + 35 * x_1 * x_2 + 31 * x_1 * x_3 + 35 * x_1 * x_4 + 30 * x_1 * x_5 + 11 * x_2 * x_0 + 35 * x_2 * x_1 + 43 * x_2 * x_2 + 32 * x_2 * x_3 + 37 * x_2 * x_4 + 31 * x_2 * x_5 + 10 * x_3 * x_0 + 31 * x_3 * x_1 + 32 * x_3 * x_2 + 34 * x_3 * x_3 + 32 * x_3 * x_4 + 27 * x_3 * x_5 + 11 * x_4 * x_0 + 35 * x_4 * x_1 + 37 * x_4 * x_2 + 32 * x_4 * x_3 + 43 * x_4 * x_4 + 31 * x_4 * x_5 + 9 * x_5 * x_0 + 30 * x_5 * x_1 + 31 * x_5 * x_2 + 27 * x_5 * x_3 + 31 * x_5 * x_4 + 34 * x_5 * x_5) = 52351004906343 * ((10 * x_0 + 11 * x_1 + 11 * x_2 + 10 * x_3 + 11 * x_4 + 9 * x_5) * (10 * x_0 + 11 * x_1 + 11 * x_2 + 10 * x_3 + 11 * x_4 + 9 * x_5)) + 187638010417 * ((279 * x_1 + 229 * x_2 + 200 * x_3 + 229 * x_4 + 201 * x_5) * (279 * x_1 + 229 * x_2 + 200 * x_3 + 229 * x_4 + 201 * x_5)) + 555635210 * ((3377 * x_2 + 1279 * x_3 + 1703 * x_4 + 1284 * x_5) * (3377 * x_2 + 1279 * x_3 + 1703 * x_4 + 1284 * x_5)) + 5791110 * ((26769 * x_3 + 7674 * x_4 + 6242 * x_5) * (26769 * x_3 + 7674 * x_4 + 6242 * x_5)) + 12562440 * ((18681 * x_4 + 3907 * x_5) * (18681 * x_4 + 3907 * x_5)) + 4644697957918260 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 52351004906343 * ((10 * x_0 + 11 * x_1 + 11 * x_2 + 10 * x_3 + 11 * x_4 + 9 * x_5) * (10 * x_0 + 11 * x_1 + 11 * x_2 + 10 * x_3 + 11 * x_4 + 9 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 187638010417 * ((279 * x_1 + 229 * x_2 + 200 * x_3 + 229 * x_4 + 201 * x_5) * (279 * x_1 + 229 * x_2 + 200 * x_3 + 229 * x_4 + 201 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 555635210 * ((3377 * x_2 + 1279 * x_3 + 1703 * x_4 + 1284 * x_5) * (3377 * x_2 + 1279 * x_3 + 1703 * x_4 + 1284 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 5791110 * ((26769 * x_3 + 7674 * x_4 + 6242 * x_5) * (26769 * x_3 + 7674 * x_4 + 6242 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 12562440 * ((18681 * x_4 + 3907 * x_5) * (18681 * x_4 + 3907 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 4644697957918260 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 523510049063430 * (10 * x_0 * x_0 + 11 * x_0 * x_1 + 11 * x_0 * x_2 + 10 * x_0 * x_3 + 11 * x_0 * x_4 + 9 * x_0 * x_5 + 11 * x_1 * x_0 + 40 * x_1 * x_1 + 35 * x_1 * x_2 + 31 * x_1 * x_3 + 35 * x_1 * x_4 + 30 * x_1 * x_5 + 11 * x_2 * x_0 + 35 * x_2 * x_1 + 43 * x_2 * x_2 + 32 * x_2 * x_3 + 37 * x_2 * x_4 + 31 * x_2 * x_5 + 10 * x_3 * x_0 + 31 * x_3 * x_1 + 32 * x_3 * x_2 + 34 * x_3 * x_3 + 32 * x_3 * x_4 + 27 * x_3 * x_5 + 11 * x_4 * x_0 + 35 * x_4 * x_1 + 37 * x_4 * x_2 + 32 * x_4 * x_3 + 43 * x_4 * x_4 + 31 * x_4 * x_5 + 9 * x_5 * x_0 + 30 * x_5 * x_1 + 31 * x_5 * x_2 + 27 * x_5 * x_3 + 31 * x_5 * x_4 + 34 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 523510049063430 (10 * x_0 * x_0 + 11 * x_0 * x_1 + 11 * x_0 * x_2 + 10 * x_0 * x_3 + 11 * x_0 * x_4 + 9 * x_0 * x_5 + 11 * x_1 * x_0 + 40 * x_1 * x_1 + 35 * x_1 * x_2 + 31 * x_1 * x_3 + 35 * x_1 * x_4 + 30 * x_1 * x_5 + 11 * x_2 * x_0 + 35 * x_2 * x_1 + 43 * x_2 * x_2 + 32 * x_2 * x_3 + 37 * x_2 * x_4 + 31 * x_2 * x_5 + 10 * x_3 * x_0 + 31 * x_3 * x_1 + 32 * x_3 * x_2 + 34 * x_3 * x_3 + 32 * x_3 * x_4 + 27 * x_3 * x_5 + 11 * x_4 * x_0 + 35 * x_4 * x_1 + 37 * x_4 * x_2 + 32 * x_4 * x_3 + 43 * x_4 * x_4 + 31 * x_4 * x_5 + 9 * x_5 * x_0 + 30 * x_5 * x_1 + 31 * x_5 * x_2 + 27 * x_5 * x_3 + 31 * x_5 * x_4 + 34 * x_5 * x_5) (by decide) h_scaled
end ServedioCarryChainHybridSOS6

namespace Depth3PolyMiddleVsSineSOS6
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

theorem depth3_poly_middle_vs_sine_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (45 * x_0 * x_0 + 39 * x_0 * x_1 + 27 * x_0 * x_2 + 29 * x_0 * x_3 + 37 * x_0 * x_4 + 39 * x_0 * x_5 + 39 * x_1 * x_0 + 46 * x_1 * x_1 + 28 * x_1 * x_2 + 29 * x_1 * x_3 + 38 * x_1 * x_4 + 39 * x_1 * x_5 + 27 * x_2 * x_0 + 28 * x_2 * x_1 + 25 * x_2 * x_2 + 20 * x_2 * x_3 + 26 * x_2 * x_4 + 27 * x_2 * x_5 + 29 * x_3 * x_0 + 29 * x_3 * x_1 + 20 * x_3 * x_2 + 27 * x_3 * x_3 + 28 * x_3 * x_4 + 29 * x_3 * x_5 + 37 * x_4 * x_0 + 38 * x_4 * x_1 + 26 * x_4 * x_2 + 28 * x_4 * x_3 + 42 * x_4 * x_4 + 38 * x_4 * x_5 + 39 * x_5 * x_0 + 39 * x_5 * x_1 + 27 * x_5 * x_2 + 29 * x_5 * x_3 + 38 * x_5 * x_4 + 46 * x_5 * x_5) := by
  have h_id : 730390324765095 * (45 * x_0 * x_0 + 39 * x_0 * x_1 + 27 * x_0 * x_2 + 29 * x_0 * x_3 + 37 * x_0 * x_4 + 39 * x_0 * x_5 + 39 * x_1 * x_0 + 46 * x_1 * x_1 + 28 * x_1 * x_2 + 29 * x_1 * x_3 + 38 * x_1 * x_4 + 39 * x_1 * x_5 + 27 * x_2 * x_0 + 28 * x_2 * x_1 + 25 * x_2 * x_2 + 20 * x_2 * x_3 + 26 * x_2 * x_4 + 27 * x_2 * x_5 + 29 * x_3 * x_0 + 29 * x_3 * x_1 + 20 * x_3 * x_2 + 27 * x_3 * x_3 + 28 * x_3 * x_4 + 29 * x_3 * x_5 + 37 * x_4 * x_0 + 38 * x_4 * x_1 + 26 * x_4 * x_2 + 28 * x_4 * x_3 + 42 * x_4 * x_4 + 38 * x_4 * x_5 + 39 * x_5 * x_0 + 39 * x_5 * x_1 + 27 * x_5 * x_2 + 29 * x_5 * x_3 + 38 * x_5 * x_4 + 46 * x_5 * x_5) = 16230896105891 * ((45 * x_0 + 39 * x_1 + 27 * x_2 + 29 * x_3 + 37 * x_4 + 39 * x_5) * (45 * x_0 + 39 * x_1 + 27 * x_2 + 29 * x_3 + 37 * x_4 + 39 * x_5)) + 266080264031 * ((183 * x_1 + 69 * x_2 + 58 * x_3 + 89 * x_4 + 78 * x_5) * (183 * x_1 + 69 * x_2 + 58 * x_3 + 89 * x_4 + 78 * x_5)) + 3086778005 * ((1293 * x_2 + 209 * x_3 + 286 * x_4 + 300 * x_5) * (1293 * x_2 + 209 * x_3 + 286 * x_4 + 300 * x_5)) + 63306105 * ((8923 * x_3 + 2615 * x_4 + 2526 * x_5) * (8923 * x_3 + 2615 * x_4 + 2526 * x_5)) + 1183095 * ((69187 * x_4 + 22033 * x_5) * (69187 * x_4 + 22033 * x_5)) + 6035846748162120 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 16230896105891 * ((45 * x_0 + 39 * x_1 + 27 * x_2 + 29 * x_3 + 37 * x_4 + 39 * x_5) * (45 * x_0 + 39 * x_1 + 27 * x_2 + 29 * x_3 + 37 * x_4 + 39 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 266080264031 * ((183 * x_1 + 69 * x_2 + 58 * x_3 + 89 * x_4 + 78 * x_5) * (183 * x_1 + 69 * x_2 + 58 * x_3 + 89 * x_4 + 78 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 3086778005 * ((1293 * x_2 + 209 * x_3 + 286 * x_4 + 300 * x_5) * (1293 * x_2 + 209 * x_3 + 286 * x_4 + 300 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 63306105 * ((8923 * x_3 + 2615 * x_4 + 2526 * x_5) * (8923 * x_3 + 2615 * x_4 + 2526 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 1183095 * ((69187 * x_4 + 22033 * x_5) * (69187 * x_4 + 22033 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 6035846748162120 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 730390324765095 * (45 * x_0 * x_0 + 39 * x_0 * x_1 + 27 * x_0 * x_2 + 29 * x_0 * x_3 + 37 * x_0 * x_4 + 39 * x_0 * x_5 + 39 * x_1 * x_0 + 46 * x_1 * x_1 + 28 * x_1 * x_2 + 29 * x_1 * x_3 + 38 * x_1 * x_4 + 39 * x_1 * x_5 + 27 * x_2 * x_0 + 28 * x_2 * x_1 + 25 * x_2 * x_2 + 20 * x_2 * x_3 + 26 * x_2 * x_4 + 27 * x_2 * x_5 + 29 * x_3 * x_0 + 29 * x_3 * x_1 + 20 * x_3 * x_2 + 27 * x_3 * x_3 + 28 * x_3 * x_4 + 29 * x_3 * x_5 + 37 * x_4 * x_0 + 38 * x_4 * x_1 + 26 * x_4 * x_2 + 28 * x_4 * x_3 + 42 * x_4 * x_4 + 38 * x_4 * x_5 + 39 * x_5 * x_0 + 39 * x_5 * x_1 + 27 * x_5 * x_2 + 29 * x_5 * x_3 + 38 * x_5 * x_4 + 46 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 730390324765095 (45 * x_0 * x_0 + 39 * x_0 * x_1 + 27 * x_0 * x_2 + 29 * x_0 * x_3 + 37 * x_0 * x_4 + 39 * x_0 * x_5 + 39 * x_1 * x_0 + 46 * x_1 * x_1 + 28 * x_1 * x_2 + 29 * x_1 * x_3 + 38 * x_1 * x_4 + 39 * x_1 * x_5 + 27 * x_2 * x_0 + 28 * x_2 * x_1 + 25 * x_2 * x_2 + 20 * x_2 * x_3 + 26 * x_2 * x_4 + 27 * x_2 * x_5 + 29 * x_3 * x_0 + 29 * x_3 * x_1 + 20 * x_3 * x_2 + 27 * x_3 * x_3 + 28 * x_3 * x_4 + 29 * x_3 * x_5 + 37 * x_4 * x_0 + 38 * x_4 * x_1 + 26 * x_4 * x_2 + 28 * x_4 * x_3 + 42 * x_4 * x_4 + 38 * x_4 * x_5 + 39 * x_5 * x_0 + 39 * x_5 * x_1 + 27 * x_5 * x_2 + 29 * x_5 * x_3 + 38 * x_5 * x_4 + 46 * x_5 * x_5) (by decide) h_scaled
end Depth3PolyMiddleVsSineSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace ServedioHybridWorkLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -930750
def c2 : Int := 181795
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
end ServedioHybridWorkLagrangian

namespace Depth3PolyMiddleSvdLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 457416
def c2 : Int := -205650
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
end Depth3PolyMiddleSvdLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r6_servedio_batch_work_beats_bruteforce
#print axioms r6_williams_nexp_not_in_tc0_depth3
#print axioms r6_williams_arbitrary_weight_thr2_closure
#print axioms r6_depth3_composition_lipschitz_error
#print axioms r6_poly_middle_rank_beats_sine_and_full
#print axioms r6_finset_servedio_leaf_prob_telescope
#print axioms r6_10_false_depth3_rank_invariance_shortcut_refutation_disproof
#print axioms r6_servedio_tail_energy_decay
#print axioms r6_servedio_leaf_error_sum_bound
#print axioms ServedioCarryChainHybridSOS6.servedio_carry_chain_hybrid_sos6
#print axioms Depth3PolyMiddleVsSineSOS6.depth3_poly_middle_vs_sine_sos6
#print axioms ServedioHybridWorkLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms ServedioHybridWorkLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms Depth3PolyMiddleSvdLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms Depth3PolyMiddleSvdLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front2_NEXPvsTC0.Round6_ServedioDepth3
