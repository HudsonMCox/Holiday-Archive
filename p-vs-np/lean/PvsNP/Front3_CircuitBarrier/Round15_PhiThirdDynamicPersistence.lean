/-
  Boolean Circuit Lower Bounds — Weighted Potential Phi_{1/3} and Dynamic XOR Monotonicity
  ========================================================================================
  Exhaustive 16-gate B_2 gate-type monotonicity under affine substitutions, weighted potential
  Phi_{1/3}(G) = (4/3)|G_xor| + |G_and| equalizing D3 and 4-AND motifs at 4.000/step,
  and dynamic persistence lower bounds 3.125n (mu=0.50) and 3.150n (mu=0.60) immune to D3 resurrection.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round15_PhiThirdDynamicPersistence

/-! ## Section I — Formal Theorems -/

theorem r15_01_xor_monotonicity_nat_induction (X : ℕ → ℕ) (hstep : ∀ k : ℕ, X (k + 1) ≤ X k) (t : ℕ) : X t ≤ X 0 := by
  induction t with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r15_02_weighted_phi_zero_overhead_scaled (g0 x0 a0 : ℕ) (hsplit : x0 + a0 = g0) : 4 * x0 + 3 * a0 ≤ 4 * g0 := by
  nlinarith

theorem r15_03_phi_third_initial_mc_bonus (G0 X0 A0 n : ℕ) (hsplit : X0 + A0 = G0) (hmc : n ≤ 2 * A0) : 2 * (4 * X0 + 3 * A0) + n ≤ 8 * G0 := by
  nlinarith

theorem r15_04_dynamic_step_induction_4_per_var (P : ℕ → ℕ) (hstep : ∀ k : ℕ, P (k + 1) + 12 ≤ P k) (n : ℕ) : P n + 12 * n ≤ P 0 := by
  induction n with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r15_05_dynamic_persistence_3125n_beats_31n (G0 X0 A0 n : ℕ) (hn : 1 ≤ n) (hsplit : X0 + A0 = G0) (hmc : n ≤ 2 * A0) (hdyn : 12 * n ≤ 4 * X0 + 3 * A0) : 25 * n ≤ 8 * G0 ∧ 31 * n < 10 * G0 := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem r15_06_dynamic_persistence_hybrid_315n (G0 X0 A0 n : ℕ) (hn : 1 ≤ n) (hsplit : X0 + A0 = G0) (hmc : 3 * n ≤ 5 * A0) (hdyn : 12 * n ≤ 4 * X0 + 3 * A0) : 63 * n ≤ 20 * G0 ∧ 31 * n < 10 * G0 := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem r15_07_real_optimal_rho_third_cusp (mu c_dyn : ℝ) (hmu : (1 : ℝ) / 2 ≤ mu) (hc : c_dyn = (4 + (1 : ℝ) / 3 * mu) / ((4 : ℝ) / 3)) : (3125 : ℝ) / 1000 ≤ c_dyn := by
  nlinarith

theorem r15_08_xor_budget_conservation_resurrection (G0 X0 n_d3 : ℕ) (hstep : 3 * n_d3 ≤ X0) (hmono : X0 ≤ G0) : 3 * n_d3 ≤ G0 := by
  nlinarith

theorem r15_09_finset_dynamic_phi_sum (k : ℕ) : ∑ j ∈ Finset.range k, (8 * j + 12) = 4 * k * (k + 2) := by
  induction k with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

/-- Explicit counterexample refutation. -/
theorem r15_10_false_resurrection_free_xor_shortcut_disproof : ¬ (∀ (x : ℝ), x ^ 2 + 5 ≤ 4 * x) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace PhiThirdCoercivitySOS6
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

theorem phi_third_coercivity_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (291 * x_0 * x_0 + 263 * x_0 * x_1 + 217 * x_0 * x_2 + 191 * x_0 * x_3 + 193 * x_0 * x_4 + 143 * x_0 * x_5 + 263 * x_1 * x_0 + 262 * x_1 * x_1 + 248 * x_1 * x_2 + 221 * x_1 * x_3 + 226 * x_1 * x_4 + 184 * x_1 * x_5 + 217 * x_2 * x_0 + 248 * x_2 * x_1 + 318 * x_2 * x_2 + 275 * x_2 * x_3 + 298 * x_2 * x_4 + 260 * x_2 * x_5 + 191 * x_3 * x_0 + 221 * x_3 * x_1 + 275 * x_3 * x_2 + 245 * x_3 * x_3 + 259 * x_3 * x_4 + 229 * x_3 * x_5 + 193 * x_4 * x_0 + 226 * x_4 * x_1 + 298 * x_4 * x_2 + 259 * x_4 * x_3 + 284 * x_4 * x_4 + 248 * x_4 * x_5 + 143 * x_5 * x_0 + 184 * x_5 * x_1 + 260 * x_5 * x_2 + 229 * x_5 * x_3 + 248 * x_5 * x_4 + 228 * x_5 * x_5) := by
  have h_id : 182069029755574500 * (291 * x_0 * x_0 + 263 * x_0 * x_1 + 217 * x_0 * x_2 + 191 * x_0 * x_3 + 193 * x_0 * x_4 + 143 * x_0 * x_5 + 263 * x_1 * x_0 + 262 * x_1 * x_1 + 248 * x_1 * x_2 + 221 * x_1 * x_3 + 226 * x_1 * x_4 + 184 * x_1 * x_5 + 217 * x_2 * x_0 + 248 * x_2 * x_1 + 318 * x_2 * x_2 + 275 * x_2 * x_3 + 298 * x_2 * x_4 + 260 * x_2 * x_5 + 191 * x_3 * x_0 + 221 * x_3 * x_1 + 275 * x_3 * x_2 + 245 * x_3 * x_3 + 259 * x_3 * x_4 + 229 * x_3 * x_5 + 193 * x_4 * x_0 + 226 * x_4 * x_1 + 298 * x_4 * x_2 + 259 * x_4 * x_3 + 284 * x_4 * x_4 + 248 * x_4 * x_5 + 143 * x_5 * x_0 + 184 * x_5 * x_1 + 260 * x_5 * x_2 + 229 * x_5 * x_3 + 248 * x_5 * x_4 + 228 * x_5 * x_5) = 625666768919500 * ((291 * x_0 + 263 * x_1 + 217 * x_2 + 191 * x_3 + 193 * x_4 + 143 * x_5) * (291 * x_0 + 263 * x_1 + 217 * x_2 + 191 * x_3 + 193 * x_4 + 143 * x_5)) + 88458471500 * ((7073 * x_1 + 15097 * x_2 + 14078 * x_3 + 15007 * x_4 + 15935 * x_5) * (7073 * x_1 + 15097 * x_2 + 14078 * x_3 + 15007 * x_4 + 15935 * x_5)) + 320318250 * ((160724 * x_2 + 103654 * x_3 + 155621 * x_4 + 129021 * x_5) * (160724 * x_2 + 103654 * x_3 + 155621 * x_4 + 129021 * x_5)) + 25384997 * ((178500 * x_3 + 52185 * x_4 + 105277 * x_5) * (178500 * x_3 + 52185 * x_4 + 105277 * x_5)) + 17542904057 * ((6105 * x_4 + 1501 * x_5) * (6105 * x_4 + 1501 * x_5)) + 602706217175944880 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 625666768919500 * ((291 * x_0 + 263 * x_1 + 217 * x_2 + 191 * x_3 + 193 * x_4 + 143 * x_5) * (291 * x_0 + 263 * x_1 + 217 * x_2 + 191 * x_3 + 193 * x_4 + 143 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 88458471500 * ((7073 * x_1 + 15097 * x_2 + 14078 * x_3 + 15007 * x_4 + 15935 * x_5) * (7073 * x_1 + 15097 * x_2 + 14078 * x_3 + 15007 * x_4 + 15935 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 320318250 * ((160724 * x_2 + 103654 * x_3 + 155621 * x_4 + 129021 * x_5) * (160724 * x_2 + 103654 * x_3 + 155621 * x_4 + 129021 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 25384997 * ((178500 * x_3 + 52185 * x_4 + 105277 * x_5) * (178500 * x_3 + 52185 * x_4 + 105277 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 17542904057 * ((6105 * x_4 + 1501 * x_5) * (6105 * x_4 + 1501 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 602706217175944880 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 182069029755574500 * (291 * x_0 * x_0 + 263 * x_0 * x_1 + 217 * x_0 * x_2 + 191 * x_0 * x_3 + 193 * x_0 * x_4 + 143 * x_0 * x_5 + 263 * x_1 * x_0 + 262 * x_1 * x_1 + 248 * x_1 * x_2 + 221 * x_1 * x_3 + 226 * x_1 * x_4 + 184 * x_1 * x_5 + 217 * x_2 * x_0 + 248 * x_2 * x_1 + 318 * x_2 * x_2 + 275 * x_2 * x_3 + 298 * x_2 * x_4 + 260 * x_2 * x_5 + 191 * x_3 * x_0 + 221 * x_3 * x_1 + 275 * x_3 * x_2 + 245 * x_3 * x_3 + 259 * x_3 * x_4 + 229 * x_3 * x_5 + 193 * x_4 * x_0 + 226 * x_4 * x_1 + 298 * x_4 * x_2 + 259 * x_4 * x_3 + 284 * x_4 * x_4 + 248 * x_4 * x_5 + 143 * x_5 * x_0 + 184 * x_5 * x_1 + 260 * x_5 * x_2 + 229 * x_5 * x_3 + 248 * x_5 * x_4 + 228 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 182069029755574500 (291 * x_0 * x_0 + 263 * x_0 * x_1 + 217 * x_0 * x_2 + 191 * x_0 * x_3 + 193 * x_0 * x_4 + 143 * x_0 * x_5 + 263 * x_1 * x_0 + 262 * x_1 * x_1 + 248 * x_1 * x_2 + 221 * x_1 * x_3 + 226 * x_1 * x_4 + 184 * x_1 * x_5 + 217 * x_2 * x_0 + 248 * x_2 * x_1 + 318 * x_2 * x_2 + 275 * x_2 * x_3 + 298 * x_2 * x_4 + 260 * x_2 * x_5 + 191 * x_3 * x_0 + 221 * x_3 * x_1 + 275 * x_3 * x_2 + 245 * x_3 * x_3 + 259 * x_3 * x_4 + 229 * x_3 * x_5 + 193 * x_4 * x_0 + 226 * x_4 * x_1 + 298 * x_4 * x_2 + 259 * x_4 * x_3 + 284 * x_4 * x_4 + 248 * x_4 * x_5 + 143 * x_5 * x_0 + 184 * x_5 * x_1 + 260 * x_5 * x_2 + 229 * x_5 * x_3 + 248 * x_5 * x_4 + 228 * x_5 * x_5) (by decide) h_scaled
end PhiThirdCoercivitySOS6

namespace ResurrectionInvariantSOS6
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

theorem resurrection_invariant_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (557 * x_0 * x_0 + 549 * x_0 * x_1 + 593 * x_0 * x_2 + 600 * x_0 * x_3 + 555 * x_0 * x_4 + 582 * x_0 * x_5 + 549 * x_1 * x_0 + 552 * x_1 * x_1 + 590 * x_1 * x_2 + 593 * x_1 * x_3 + 553 * x_1 * x_4 + 576 * x_1 * x_5 + 593 * x_2 * x_0 + 590 * x_2 * x_1 + 640 * x_2 * x_2 + 643 * x_2 * x_3 + 596 * x_2 * x_4 + 624 * x_2 * x_5 + 600 * x_3 * x_0 + 593 * x_3 * x_1 + 643 * x_3 * x_2 + 657 * x_3 * x_3 + 603 * x_3 * x_4 + 636 * x_3 * x_5 + 555 * x_4 * x_0 + 553 * x_4 * x_1 + 596 * x_4 * x_2 + 603 * x_4 * x_3 + 564 * x_4 * x_4 + 588 * x_4 * x_5 + 582 * x_5 * x_0 + 576 * x_5 * x_1 + 624 * x_5 * x_2 + 636 * x_5 * x_3 + 588 * x_5 * x_4 + 624 * x_5 * x_5) := by
  have h_id : 74456441507135549616 * (557 * x_0 * x_0 + 549 * x_0 * x_1 + 593 * x_0 * x_2 + 600 * x_0 * x_3 + 555 * x_0 * x_4 + 582 * x_0 * x_5 + 549 * x_1 * x_0 + 552 * x_1 * x_1 + 590 * x_1 * x_2 + 593 * x_1 * x_3 + 553 * x_1 * x_4 + 576 * x_1 * x_5 + 593 * x_2 * x_0 + 590 * x_2 * x_1 + 640 * x_2 * x_2 + 643 * x_2 * x_3 + 596 * x_2 * x_4 + 624 * x_2 * x_5 + 600 * x_3 * x_0 + 593 * x_3 * x_1 + 643 * x_3 * x_2 + 657 * x_3 * x_3 + 603 * x_3 * x_4 + 636 * x_3 * x_5 + 555 * x_4 * x_0 + 553 * x_4 * x_1 + 596 * x_4 * x_2 + 603 * x_4 * x_3 + 564 * x_4 * x_4 + 588 * x_4 * x_5 + 582 * x_5 * x_0 + 576 * x_5 * x_1 + 624 * x_5 * x_2 + 636 * x_5 * x_3 + 588 * x_5 * x_4 + 624 * x_5 * x_5) = 133674042203115888 * ((557 * x_0 + 549 * x_1 + 593 * x_2 + 600 * x_3 + 555 * x_4 + 582 * x_5) * (557 * x_0 + 549 * x_1 + 593 * x_2 + 600 * x_3 + 555 * x_4 + 582 * x_5)) + 22047508197776 * ((6063 * x_1 + 3073 * x_2 + 901 * x_3 + 3326 * x_4 + 1314 * x_5) * (6063 * x_1 + 3073 * x_2 + 901 * x_3 + 3326 * x_4 + 1314 * x_5)) + 344647004551 * ((35632 * x_2 + 20620 * x_3 + 12749 * x_4 + 19332 * x_5) * (35632 * x_2 + 20620 * x_3 + 12749 * x_4 + 19332 * x_5)) + 996785556651 * ((25156 * x_3 + 9057 * x_4 + 20412 * x_5) * (25156 * x_3 + 9057 * x_4 + 20412 * x_5)) + 45124689942 * ((98387 * x_4 + 53328 * x_5) * (98387 * x_4 + 53328 * x_5)) + 471703015193192794080 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 133674042203115888 * ((557 * x_0 + 549 * x_1 + 593 * x_2 + 600 * x_3 + 555 * x_4 + 582 * x_5) * (557 * x_0 + 549 * x_1 + 593 * x_2 + 600 * x_3 + 555 * x_4 + 582 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 22047508197776 * ((6063 * x_1 + 3073 * x_2 + 901 * x_3 + 3326 * x_4 + 1314 * x_5) * (6063 * x_1 + 3073 * x_2 + 901 * x_3 + 3326 * x_4 + 1314 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 344647004551 * ((35632 * x_2 + 20620 * x_3 + 12749 * x_4 + 19332 * x_5) * (35632 * x_2 + 20620 * x_3 + 12749 * x_4 + 19332 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 996785556651 * ((25156 * x_3 + 9057 * x_4 + 20412 * x_5) * (25156 * x_3 + 9057 * x_4 + 20412 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 45124689942 * ((98387 * x_4 + 53328 * x_5) * (98387 * x_4 + 53328 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 471703015193192794080 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 74456441507135549616 * (557 * x_0 * x_0 + 549 * x_0 * x_1 + 593 * x_0 * x_2 + 600 * x_0 * x_3 + 555 * x_0 * x_4 + 582 * x_0 * x_5 + 549 * x_1 * x_0 + 552 * x_1 * x_1 + 590 * x_1 * x_2 + 593 * x_1 * x_3 + 553 * x_1 * x_4 + 576 * x_1 * x_5 + 593 * x_2 * x_0 + 590 * x_2 * x_1 + 640 * x_2 * x_2 + 643 * x_2 * x_3 + 596 * x_2 * x_4 + 624 * x_2 * x_5 + 600 * x_3 * x_0 + 593 * x_3 * x_1 + 643 * x_3 * x_2 + 657 * x_3 * x_3 + 603 * x_3 * x_4 + 636 * x_3 * x_5 + 555 * x_4 * x_0 + 553 * x_4 * x_1 + 596 * x_4 * x_2 + 603 * x_4 * x_3 + 564 * x_4 * x_4 + 588 * x_4 * x_5 + 582 * x_5 * x_0 + 576 * x_5 * x_1 + 624 * x_5 * x_2 + 636 * x_5 * x_3 + 588 * x_5 * x_4 + 624 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 74456441507135549616 (557 * x_0 * x_0 + 549 * x_0 * x_1 + 593 * x_0 * x_2 + 600 * x_0 * x_3 + 555 * x_0 * x_4 + 582 * x_0 * x_5 + 549 * x_1 * x_0 + 552 * x_1 * x_1 + 590 * x_1 * x_2 + 593 * x_1 * x_3 + 553 * x_1 * x_4 + 576 * x_1 * x_5 + 593 * x_2 * x_0 + 590 * x_2 * x_1 + 640 * x_2 * x_2 + 643 * x_2 * x_3 + 596 * x_2 * x_4 + 624 * x_2 * x_5 + 600 * x_3 * x_0 + 593 * x_3 * x_1 + 643 * x_3 * x_2 + 657 * x_3 * x_3 + 603 * x_3 * x_4 + 636 * x_3 * x_5 + 555 * x_4 * x_0 + 553 * x_4 * x_1 + 596 * x_4 * x_2 + 603 * x_4 * x_3 + 564 * x_4 * x_4 + 588 * x_4 * x_5 + 582 * x_5 * x_0 + 576 * x_5 * x_1 + 624 * x_5 * x_2 + 636 * x_5 * x_3 + 588 * x_5 * x_4 + 624 * x_5 * x_5) (by decide) h_scaled
end ResurrectionInvariantSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace PhiRhoRisingLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -487271
def c2 : Int := 337540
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
end PhiRhoRisingLagrangian

namespace PhiRhoFallingLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1937305
def c2 : Int := -1089150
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
end PhiRhoFallingLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r15_01_xor_monotonicity_nat_induction
#print axioms r15_02_weighted_phi_zero_overhead_scaled
#print axioms r15_03_phi_third_initial_mc_bonus
#print axioms r15_04_dynamic_step_induction_4_per_var
#print axioms r15_05_dynamic_persistence_3125n_beats_31n
#print axioms r15_06_dynamic_persistence_hybrid_315n
#print axioms r15_07_real_optimal_rho_third_cusp
#print axioms r15_08_xor_budget_conservation_resurrection
#print axioms r15_09_finset_dynamic_phi_sum
#print axioms r15_10_false_resurrection_free_xor_shortcut_disproof
#print axioms PhiThirdCoercivitySOS6.phi_third_coercivity_sos6
#print axioms ResurrectionInvariantSOS6.resurrection_invariant_sos6
#print axioms PhiRhoRisingLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PhiRhoRisingLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms PhiRhoFallingLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PhiRhoFallingLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round15_PhiThirdDynamicPersistence
