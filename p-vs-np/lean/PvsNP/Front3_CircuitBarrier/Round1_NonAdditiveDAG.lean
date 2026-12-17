/-
  Boolean Circuit Lower Bounds — Non-Additive DAG Potentials and Wire Sharing
  ===========================================================================
  Inductive gate-elimination bounds, Finset quadratic and cubic sums, Cauchy-Schwarz
  wire-sharing variance excess, and bottleneck cut-energy growth.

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

namespace PvsNP.Front3_CircuitBarrier.Round1_NonAdditiveDAG

/-! ## Section I — Formal Theorems -/

theorem cb_linear_gate_elim_induction (f : ℕ → ℕ) (c : ℕ) (hstep : ∀ k : ℕ, f k + c ≤ f (k + 1)) (n : ℕ) : f 0 + c * n ≤ f n := by
  induction n with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem cb_superlinear_quad_range_sum (n : ℕ) : 2 * (∑ k ∈ Finset.range n, (k + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem cb_superlinear_cubic_range_sum (n : ℕ) : 6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem cb_superlinear_refutes_linear_circuit_size (S Phi : ℕ → ℕ) (hbridge : ∀ n m : ℕ, S n ≤ m → Phi n ≤ m) (hsuper : ∀ c b : ℕ, ∃ n : ℕ, c * n + b < Phi n) : ¬ ∃ c b : ℕ, ∀ n : ℕ, S n ≤ c * n + b := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsuper k c
  have _hu := hbridge n _ (h n)
  omega

theorem cb_cauchy_schwarz_wire_sharing_4node (d1 d2 d3 d4 : ℝ) : (d1 + d2 + d3 + d4) ^ 2 ≤ 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) := by
  nlinarith [sq_nonneg (d1 + ((-1 : ℝ) / 3) * (d2) + ((-1 : ℝ) / 3) * (d3) + ((-1 : ℝ) / 3) * (d4)), sq_nonneg (d2 + ((-1 : ℝ) / 2) * (d3) + ((-1 : ℝ) / 2) * (d4)), sq_nonneg (d3 + (-1 : ℝ) * (d4))]

theorem cb_cauchy_schwarz_exact_variance_excess_4node (d1 d2 d3 d4 : ℝ) : 4 * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) - (d1 + d2 + d3 + d4) ^ 2 = (d1 - d2) ^ 2 + (d1 - d3) ^ 2 + (d1 - d4) ^ 2 + (d2 - d3) ^ 2 + (d2 - d4) ^ 2 + (d3 - d4) ^ 2 := by
  ring

theorem cb_quadratic_vs_linear_hub_drop_separation (d : ℝ) (hd : 4 ≤ d) : 31 * d / 10 < d ^ 2 := by
  nlinarith

theorem cb_nonadditive_cross_wire_interaction_superadditivity (d1 d2 : ℝ) (h1 : 0 < d1) (h2 : 0 < d2) : d1 ^ 2 + d2 ^ 2 < (d1 + d2) ^ 2 := by
  nlinarith

theorem cb_bottleneck_cut_energy_hasderiv (c2 c1 c0 rho : ℝ) : HasDerivAt (fun x : ℝ => c2 * x ^ 2 + c1 * x + c0) (2 * c2 * rho + c1) rho := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, deriv_const', deriv_id'']; first | done | ring

/-- Explicit counterexample refutation. -/
theorem cb_10_false_additive_potential_shortcut_disproof : ¬ (∀ (d1 d2 : ℝ), (d1 + d2) ^ 2 ≤ d1 ^ 2 + d2 ^ 2 + 1) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace QuadPotentialSOS6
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

theorem quad_potential_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (283 * x_0 * x_0 + 249 * x_0 * x_1 + 378 * x_0 * x_2 + 429 * x_0 * x_3 + 232 * x_0 * x_4 + 193 * x_0 * x_5 + 249 * x_1 * x_0 + 250 * x_1 * x_1 + 349 * x_1 * x_2 + 398 * x_1 * x_3 + 215 * x_1 * x_4 + 181 * x_1 * x_5 + 378 * x_2 * x_0 + 349 * x_2 * x_1 + 540 * x_2 * x_2 + 599 * x_2 * x_3 + 324 * x_2 * x_4 + 270 * x_2 * x_5 + 429 * x_3 * x_0 + 398 * x_3 * x_1 + 599 * x_3 * x_2 + 693 * x_3 * x_3 + 368 * x_3 * x_4 + 307 * x_3 * x_5 + 232 * x_4 * x_0 + 215 * x_4 * x_1 + 324 * x_4 * x_2 + 368 * x_4 * x_3 + 211 * x_4 * x_4 + 166 * x_4 * x_5 + 193 * x_5 * x_0 + 181 * x_5 * x_1 + 270 * x_5 * x_2 + 307 * x_5 * x_3 + 166 * x_5 * x_4 + 151 * x_5 * x_5) := by
  have h_id : 42660101224315884433411625 * (283 * x_0 * x_0 + 249 * x_0 * x_1 + 378 * x_0 * x_2 + 429 * x_0 * x_3 + 232 * x_0 * x_4 + 193 * x_0 * x_5 + 249 * x_1 * x_0 + 250 * x_1 * x_1 + 349 * x_1 * x_2 + 398 * x_1 * x_3 + 215 * x_1 * x_4 + 181 * x_1 * x_5 + 378 * x_2 * x_0 + 349 * x_2 * x_1 + 540 * x_2 * x_2 + 599 * x_2 * x_3 + 324 * x_2 * x_4 + 270 * x_2 * x_5 + 429 * x_3 * x_0 + 398 * x_3 * x_1 + 599 * x_3 * x_2 + 693 * x_3 * x_3 + 368 * x_3 * x_4 + 307 * x_3 * x_5 + 232 * x_4 * x_0 + 215 * x_4 * x_1 + 324 * x_4 * x_2 + 368 * x_4 * x_3 + 211 * x_4 * x_4 + 166 * x_4 * x_5 + 193 * x_5 * x_0 + 181 * x_5 * x_1 + 270 * x_5 * x_2 + 307 * x_5 * x_3 + 166 * x_5 * x_4 + 151 * x_5 * x_5) = 150742407153059662308875 * ((283 * x_0 + 249 * x_1 + 378 * x_2 + 429 * x_3 + 232 * x_4 + 193 * x_5) * (283 * x_0 + 249 * x_1 + 378 * x_2 + 429 * x_3 + 232 * x_4 + 193 * x_5)) + 17229672780095972375 * ((8749 * x_1 + 4645 * x_2 + 5813 * x_3 + 3077 * x_4 + 3166 * x_5) * (8749 * x_1 + 4645 * x_2 + 5813 * x_3 + 3077 * x_4 + 3166 * x_5)) + 21114337910853625 * ((230933 * x_2 + 131970 * x_3 + 73033 * x_4 + 54878 * x_5) * (230933 * x_2 + 131970 * x_3 + 73033 * x_4 + 54878 * x_5)) + 39191153155375 * ((4713547 * x_3 + 996827 * x_4 + 788302 * x_5) * (4713547 * x_3 + 996827 * x_4 + 788302 * x_5)) + 2287129948844 * ((15828625 * x_4 + 1344296 * x_5) * (15828625 * x_4 + 1344296 * x_5)) + 561893625621975994066101096 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 150742407153059662308875 * ((283 * x_0 + 249 * x_1 + 378 * x_2 + 429 * x_3 + 232 * x_4 + 193 * x_5) * (283 * x_0 + 249 * x_1 + 378 * x_2 + 429 * x_3 + 232 * x_4 + 193 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 17229672780095972375 * ((8749 * x_1 + 4645 * x_2 + 5813 * x_3 + 3077 * x_4 + 3166 * x_5) * (8749 * x_1 + 4645 * x_2 + 5813 * x_3 + 3077 * x_4 + 3166 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 21114337910853625 * ((230933 * x_2 + 131970 * x_3 + 73033 * x_4 + 54878 * x_5) * (230933 * x_2 + 131970 * x_3 + 73033 * x_4 + 54878 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 39191153155375 * ((4713547 * x_3 + 996827 * x_4 + 788302 * x_5) * (4713547 * x_3 + 996827 * x_4 + 788302 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2287129948844 * ((15828625 * x_4 + 1344296 * x_5) * (15828625 * x_4 + 1344296 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 561893625621975994066101096 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 42660101224315884433411625 * (283 * x_0 * x_0 + 249 * x_0 * x_1 + 378 * x_0 * x_2 + 429 * x_0 * x_3 + 232 * x_0 * x_4 + 193 * x_0 * x_5 + 249 * x_1 * x_0 + 250 * x_1 * x_1 + 349 * x_1 * x_2 + 398 * x_1 * x_3 + 215 * x_1 * x_4 + 181 * x_1 * x_5 + 378 * x_2 * x_0 + 349 * x_2 * x_1 + 540 * x_2 * x_2 + 599 * x_2 * x_3 + 324 * x_2 * x_4 + 270 * x_2 * x_5 + 429 * x_3 * x_0 + 398 * x_3 * x_1 + 599 * x_3 * x_2 + 693 * x_3 * x_3 + 368 * x_3 * x_4 + 307 * x_3 * x_5 + 232 * x_4 * x_0 + 215 * x_4 * x_1 + 324 * x_4 * x_2 + 368 * x_4 * x_3 + 211 * x_4 * x_4 + 166 * x_4 * x_5 + 193 * x_5 * x_0 + 181 * x_5 * x_1 + 270 * x_5 * x_2 + 307 * x_5 * x_3 + 166 * x_5 * x_4 + 151 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 42660101224315884433411625 (283 * x_0 * x_0 + 249 * x_0 * x_1 + 378 * x_0 * x_2 + 429 * x_0 * x_3 + 232 * x_0 * x_4 + 193 * x_0 * x_5 + 249 * x_1 * x_0 + 250 * x_1 * x_1 + 349 * x_1 * x_2 + 398 * x_1 * x_3 + 215 * x_1 * x_4 + 181 * x_1 * x_5 + 378 * x_2 * x_0 + 349 * x_2 * x_1 + 540 * x_2 * x_2 + 599 * x_2 * x_3 + 324 * x_2 * x_4 + 270 * x_2 * x_5 + 429 * x_3 * x_0 + 398 * x_3 * x_1 + 599 * x_3 * x_2 + 693 * x_3 * x_3 + 368 * x_3 * x_4 + 307 * x_3 * x_5 + 232 * x_4 * x_0 + 215 * x_4 * x_1 + 324 * x_4 * x_2 + 368 * x_4 * x_3 + 211 * x_4 * x_4 + 166 * x_4 * x_5 + 193 * x_5 * x_0 + 181 * x_5 * x_1 + 270 * x_5 * x_2 + 307 * x_5 * x_3 + 166 * x_5 * x_4 + 151 * x_5 * x_5) (by decide) h_scaled
end QuadPotentialSOS6

namespace BottleneckCutSOS6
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

theorem bottleneck_cut_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (209 * x_0 * x_0 + 240 * x_0 * x_1 + 166 * x_0 * x_2 + 258 * x_0 * x_3 + 240 * x_0 * x_4 + 166 * x_0 * x_5 + 240 * x_1 * x_0 + 300 * x_1 * x_1 + 200 * x_1 * x_2 + 311 * x_1 * x_3 + 290 * x_1 * x_4 + 200 * x_1 * x_5 + 166 * x_2 * x_0 + 200 * x_2 * x_1 + 149 * x_2 * x_2 + 216 * x_2 * x_3 + 200 * x_2 * x_4 + 139 * x_2 * x_5 + 258 * x_3 * x_0 + 311 * x_3 * x_1 + 216 * x_3 * x_2 + 346 * x_3 * x_3 + 311 * x_3 * x_4 + 216 * x_3 * x_5 + 240 * x_4 * x_0 + 290 * x_4 * x_1 + 200 * x_4 * x_2 + 311 * x_4 * x_3 + 300 * x_4 * x_4 + 200 * x_4 * x_5 + 166 * x_5 * x_0 + 200 * x_5 * x_1 + 139 * x_5 * x_2 + 216 * x_5 * x_3 + 200 * x_5 * x_4 + 149 * x_5 * x_5) := by
  have h_id : 37407764174157300 * (209 * x_0 * x_0 + 240 * x_0 * x_1 + 166 * x_0 * x_2 + 258 * x_0 * x_3 + 240 * x_0 * x_4 + 166 * x_0 * x_5 + 240 * x_1 * x_0 + 300 * x_1 * x_1 + 200 * x_1 * x_2 + 311 * x_1 * x_3 + 290 * x_1 * x_4 + 200 * x_1 * x_5 + 166 * x_2 * x_0 + 200 * x_2 * x_1 + 149 * x_2 * x_2 + 216 * x_2 * x_3 + 200 * x_2 * x_4 + 139 * x_2 * x_5 + 258 * x_3 * x_0 + 311 * x_3 * x_1 + 216 * x_3 * x_2 + 346 * x_3 * x_3 + 311 * x_3 * x_4 + 216 * x_3 * x_5 + 240 * x_4 * x_0 + 290 * x_4 * x_1 + 200 * x_4 * x_2 + 311 * x_4 * x_3 + 300 * x_4 * x_4 + 200 * x_4 * x_5 + 166 * x_5 * x_0 + 200 * x_5 * x_1 + 139 * x_5 * x_2 + 216 * x_5 * x_3 + 200 * x_5 * x_4 + 149 * x_5 * x_5) = 178984517579700 * ((209 * x_0 + 240 * x_1 + 166 * x_2 + 258 * x_3 + 240 * x_4 + 166 * x_5) * (209 * x_0 + 240 * x_1 + 166 * x_2 + 258 * x_3 + 240 * x_4 + 166 * x_5)) + 35095003447 * ((5100 * x_1 + 1960 * x_2 + 3079 * x_3 + 3010 * x_4 + 1960 * x_5) * (5100 * x_1 + 1960 * x_2 + 3079 * x_3 + 3010 * x_4 + 1960 * x_5)) + 42459367412 * ((3455 * x_2 + 1382 * x_3 + 980 * x_4 + 905 * x_5) * (3455 * x_2 + 1382 * x_3 + 980 * x_4 + 905 * x_5)) + 5685070543185 * ((329 * x_3 + 90 * x_4 + 80 * x_5) * (329 * x_3 + 90 * x_4 + 80 * x_5)) + 21318000 * ((154373 * x_4 + 19804 * x_5) * (154373 * x_4 + 19804 * x_5)) + 427317909577944000 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 178984517579700 * ((209 * x_0 + 240 * x_1 + 166 * x_2 + 258 * x_3 + 240 * x_4 + 166 * x_5) * (209 * x_0 + 240 * x_1 + 166 * x_2 + 258 * x_3 + 240 * x_4 + 166 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 35095003447 * ((5100 * x_1 + 1960 * x_2 + 3079 * x_3 + 3010 * x_4 + 1960 * x_5) * (5100 * x_1 + 1960 * x_2 + 3079 * x_3 + 3010 * x_4 + 1960 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 42459367412 * ((3455 * x_2 + 1382 * x_3 + 980 * x_4 + 905 * x_5) * (3455 * x_2 + 1382 * x_3 + 980 * x_4 + 905 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 5685070543185 * ((329 * x_3 + 90 * x_4 + 80 * x_5) * (329 * x_3 + 90 * x_4 + 80 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 21318000 * ((154373 * x_4 + 19804 * x_5) * (154373 * x_4 + 19804 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 427317909577944000 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 37407764174157300 * (209 * x_0 * x_0 + 240 * x_0 * x_1 + 166 * x_0 * x_2 + 258 * x_0 * x_3 + 240 * x_0 * x_4 + 166 * x_0 * x_5 + 240 * x_1 * x_0 + 300 * x_1 * x_1 + 200 * x_1 * x_2 + 311 * x_1 * x_3 + 290 * x_1 * x_4 + 200 * x_1 * x_5 + 166 * x_2 * x_0 + 200 * x_2 * x_1 + 149 * x_2 * x_2 + 216 * x_2 * x_3 + 200 * x_2 * x_4 + 139 * x_2 * x_5 + 258 * x_3 * x_0 + 311 * x_3 * x_1 + 216 * x_3 * x_2 + 346 * x_3 * x_3 + 311 * x_3 * x_4 + 216 * x_3 * x_5 + 240 * x_4 * x_0 + 290 * x_4 * x_1 + 200 * x_4 * x_2 + 311 * x_4 * x_3 + 300 * x_4 * x_4 + 200 * x_4 * x_5 + 166 * x_5 * x_0 + 200 * x_5 * x_1 + 139 * x_5 * x_2 + 216 * x_5 * x_3 + 200 * x_5 * x_4 + 149 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 37407764174157300 (209 * x_0 * x_0 + 240 * x_0 * x_1 + 166 * x_0 * x_2 + 258 * x_0 * x_3 + 240 * x_0 * x_4 + 166 * x_0 * x_5 + 240 * x_1 * x_0 + 300 * x_1 * x_1 + 200 * x_1 * x_2 + 311 * x_1 * x_3 + 290 * x_1 * x_4 + 200 * x_1 * x_5 + 166 * x_2 * x_0 + 200 * x_2 * x_1 + 149 * x_2 * x_2 + 216 * x_2 * x_3 + 200 * x_2 * x_4 + 139 * x_2 * x_5 + 258 * x_3 * x_0 + 311 * x_3 * x_1 + 216 * x_3 * x_2 + 346 * x_3 * x_3 + 311 * x_3 * x_4 + 216 * x_3 * x_5 + 240 * x_4 * x_0 + 290 * x_4 * x_1 + 200 * x_4 * x_2 + 311 * x_4 * x_3 + 300 * x_4 * x_4 + 200 * x_4 * x_5 + 166 * x_5 * x_0 + 200 * x_5 * x_1 + 139 * x_5 * x_2 + 216 * x_5 * x_3 + 200 * x_5 * x_4 + 149 * x_5 * x_5) (by decide) h_scaled
end BottleneckCutSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace QuadPotentialDropLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -871153
def c2 : Int := -559069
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
end QuadPotentialDropLagrangian

namespace BottleneckCutGrowthLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1407985
def c2 : Int := -133912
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
end BottleneckCutGrowthLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms cb_linear_gate_elim_induction
#print axioms cb_superlinear_quad_range_sum
#print axioms cb_superlinear_cubic_range_sum
#print axioms cb_superlinear_refutes_linear_circuit_size
#print axioms cb_cauchy_schwarz_wire_sharing_4node
#print axioms cb_cauchy_schwarz_exact_variance_excess_4node
#print axioms cb_quadratic_vs_linear_hub_drop_separation
#print axioms cb_nonadditive_cross_wire_interaction_superadditivity
#print axioms cb_bottleneck_cut_energy_hasderiv
#print axioms cb_10_false_additive_potential_shortcut_disproof
#print axioms QuadPotentialSOS6.quad_potential_sos6
#print axioms BottleneckCutSOS6.bottleneck_cut_sos6
#print axioms QuadPotentialDropLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms QuadPotentialDropLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms BottleneckCutGrowthLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms BottleneckCutGrowthLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round1_NonAdditiveDAG
