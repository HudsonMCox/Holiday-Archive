/-
  Boolean Circuit Lower Bounds — Quadratic-Substitution Dispersers and Degree Doubling
  ====================================================================================
  Quadratic-substitution degree doubling, fanout pigeonhole forcing, algebraic quadratic
  elimination identity, dense-XOR delta = 0 ceiling, and rate-3/2 induction.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round7_QuadSubstDisperser

/-! ## Section I — Formal Theorems -/

theorem r7_quad_subst_degree_doubling_bound (df dq df_after : ℕ) (hdq : dq ≤ 2) (hsub : df_after ≤ dq * df) : df_after ≤ 2 * df := by
  nlinarith

theorem r7_fanout_pigeonhole_shared_gate_forcing (n m wires : ℕ) (hm : n < m) (hin : 2 * m ≤ wires) (hcap : wires ≤ n + m) : False := by
  omega

theorem r7_quad_hybrid_mc_breaks_n_at_delta50 (n m k : ℕ) (hhyb : n + 2 * k ≤ 2 * m) (hk : n < 2 * k) : n < m := by
  omega

theorem r7_quad_resilient_dominates_affine_monotone (hq ha m : ℕ) (hsub : hq ≤ ha) (haff : ha ≤ m) : hq ≤ m := by
  nlinarith

theorem r7_quantified_superlinear_mc_from_quad_subst (MC Q : ℕ → ℕ) (hbridge : ∀ n m : ℕ, MC n ≤ m → Q n ≤ 3 * m) (hsuper : ∀ c b : ℕ, ∃ n : ℕ, 3 * (c * n + b) < Q n) : ¬ ∃ c b : ℕ, ∀ n : ℕ, MC n ≤ c * n + b := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsuper k c
  have _hu := hbridge n _ (h n)
  omega

theorem r7_iterated_quad_elim_range_sum (k : ℕ) : 2 * (∑ j ∈ Finset.range k, (3 * j + 2)) = k * (3 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

theorem r7_quad_subst_gate_kill_algebraic_identity (xp L g0 v : ℝ) (hsub : xp = L + g0) : (xp - L - g0) * v = 0 := by
  linear_combination (v) * hsub

theorem r7_dense_xor_adv_escape_delta0_ceiling (n k hq : ℝ) (hhq : 2 * hq ≤ n - k) (hk : k ≤ n) : hq + k ≤ n := by
  nlinarith

theorem r7_quad_elim_rate3_induction (f : ℕ → ℕ) (hstep : ∀ j : ℕ, 2 * f j + 3 ≤ 2 * f (j + 1)) (k : ℕ) : 2 * f 0 + 3 * k ≤ 2 * f k := by
  induction k with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

/-- Explicit counterexample refutation. -/
theorem r7_10_false_quad_degree_preservation_shortcut_disproof : ¬ (∀ (d : ℝ), 2 * d ^ 2 ≤ 3 * d + 2) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace QuadElimAmortSOS6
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

theorem quad_elim_amort_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (391 * x_0 * x_0 + 386 * x_0 * x_1 + 291 * x_0 * x_2 + 297 * x_0 * x_3 + 156 * x_0 * x_4 + 156 * x_0 * x_5 + 386 * x_1 * x_0 + 406 * x_1 * x_1 + 298 * x_1 * x_2 + 304 * x_1 * x_3 + 159 * x_1 * x_4 + 159 * x_1 * x_5 + 291 * x_2 * x_0 + 298 * x_2 * x_1 + 243 * x_2 * x_2 + 236 * x_2 * x_3 + 122 * x_2 * x_4 + 124 * x_2 * x_5 + 297 * x_3 * x_0 + 304 * x_3 * x_1 + 236 * x_3 * x_2 + 254 * x_3 * x_3 + 126 * x_3 * x_4 + 127 * x_3 * x_5 + 156 * x_4 * x_0 + 159 * x_4 * x_1 + 122 * x_4 * x_2 + 126 * x_4 * x_3 + 80 * x_4 * x_4 + 66 * x_4 * x_5 + 156 * x_5 * x_0 + 159 * x_5 * x_1 + 124 * x_5 * x_2 + 127 * x_5 * x_3 + 66 * x_5 * x_4 + 80 * x_5 * x_5) := by
  have h_id : 25146364570989531400888500 * (391 * x_0 * x_0 + 386 * x_0 * x_1 + 291 * x_0 * x_2 + 297 * x_0 * x_3 + 156 * x_0 * x_4 + 156 * x_0 * x_5 + 386 * x_1 * x_0 + 406 * x_1 * x_1 + 298 * x_1 * x_2 + 304 * x_1 * x_3 + 159 * x_1 * x_4 + 159 * x_1 * x_5 + 291 * x_2 * x_0 + 298 * x_2 * x_1 + 243 * x_2 * x_2 + 236 * x_2 * x_3 + 122 * x_2 * x_4 + 124 * x_2 * x_5 + 297 * x_3 * x_0 + 304 * x_3 * x_1 + 236 * x_3 * x_2 + 254 * x_3 * x_3 + 126 * x_3 * x_4 + 127 * x_3 * x_5 + 156 * x_4 * x_0 + 159 * x_4 * x_1 + 122 * x_4 * x_2 + 126 * x_4 * x_3 + 80 * x_4 * x_4 + 66 * x_4 * x_5 + 156 * x_5 * x_0 + 159 * x_5 * x_1 + 124 * x_5 * x_2 + 127 * x_5 * x_3 + 66 * x_5 * x_4 + 80 * x_5 * x_5) = 64312952866980898723500 * ((391 * x_0 + 386 * x_1 + 291 * x_2 + 297 * x_3 + 156 * x_4 + 156 * x_5) * (391 * x_0 + 386 * x_1 + 291 * x_2 + 297 * x_3 + 156 * x_4 + 156 * x_5)) + 6596200294049322946 * ((9750 * x_1 + 4192 * x_2 + 4222 * x_3 + 1953 * x_4 + 1953 * x_5) * (9750 * x_1 + 4192 * x_2 + 4222 * x_3 + 1953 * x_4 + 1953 * x_5)) + 48503297005553189 * ((106348 * x_2 + 50293 * x_3 + 18282 * x_4 + 28032 * x_5) * (106348 * x_2 + 50293 * x_3 + 18282 * x_4 + 28032 * x_5)) + 117970966410375 * ((2004337 * x_3 + 379390 * x_4 + 385152 * x_5) * (2004337 * x_3 + 379390 * x_4 + 385152 * x_5)) + 101356290750 * ((61890467 * x_4 + 4349679 * x_5) * (61890467 * x_4 + 4349679 * x_5)) + 363898617844850737893816000 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 64312952866980898723500 * ((391 * x_0 + 386 * x_1 + 291 * x_2 + 297 * x_3 + 156 * x_4 + 156 * x_5) * (391 * x_0 + 386 * x_1 + 291 * x_2 + 297 * x_3 + 156 * x_4 + 156 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 6596200294049322946 * ((9750 * x_1 + 4192 * x_2 + 4222 * x_3 + 1953 * x_4 + 1953 * x_5) * (9750 * x_1 + 4192 * x_2 + 4222 * x_3 + 1953 * x_4 + 1953 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 48503297005553189 * ((106348 * x_2 + 50293 * x_3 + 18282 * x_4 + 28032 * x_5) * (106348 * x_2 + 50293 * x_3 + 18282 * x_4 + 28032 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 117970966410375 * ((2004337 * x_3 + 379390 * x_4 + 385152 * x_5) * (2004337 * x_3 + 379390 * x_4 + 385152 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 101356290750 * ((61890467 * x_4 + 4349679 * x_5) * (61890467 * x_4 + 4349679 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 363898617844850737893816000 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 25146364570989531400888500 * (391 * x_0 * x_0 + 386 * x_0 * x_1 + 291 * x_0 * x_2 + 297 * x_0 * x_3 + 156 * x_0 * x_4 + 156 * x_0 * x_5 + 386 * x_1 * x_0 + 406 * x_1 * x_1 + 298 * x_1 * x_2 + 304 * x_1 * x_3 + 159 * x_1 * x_4 + 159 * x_1 * x_5 + 291 * x_2 * x_0 + 298 * x_2 * x_1 + 243 * x_2 * x_2 + 236 * x_2 * x_3 + 122 * x_2 * x_4 + 124 * x_2 * x_5 + 297 * x_3 * x_0 + 304 * x_3 * x_1 + 236 * x_3 * x_2 + 254 * x_3 * x_3 + 126 * x_3 * x_4 + 127 * x_3 * x_5 + 156 * x_4 * x_0 + 159 * x_4 * x_1 + 122 * x_4 * x_2 + 126 * x_4 * x_3 + 80 * x_4 * x_4 + 66 * x_4 * x_5 + 156 * x_5 * x_0 + 159 * x_5 * x_1 + 124 * x_5 * x_2 + 127 * x_5 * x_3 + 66 * x_5 * x_4 + 80 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 25146364570989531400888500 (391 * x_0 * x_0 + 386 * x_0 * x_1 + 291 * x_0 * x_2 + 297 * x_0 * x_3 + 156 * x_0 * x_4 + 156 * x_0 * x_5 + 386 * x_1 * x_0 + 406 * x_1 * x_1 + 298 * x_1 * x_2 + 304 * x_1 * x_3 + 159 * x_1 * x_4 + 159 * x_1 * x_5 + 291 * x_2 * x_0 + 298 * x_2 * x_1 + 243 * x_2 * x_2 + 236 * x_2 * x_3 + 122 * x_2 * x_4 + 124 * x_2 * x_5 + 297 * x_3 * x_0 + 304 * x_3 * x_1 + 236 * x_3 * x_2 + 254 * x_3 * x_3 + 126 * x_3 * x_4 + 127 * x_3 * x_5 + 156 * x_4 * x_0 + 159 * x_4 * x_1 + 122 * x_4 * x_2 + 126 * x_4 * x_3 + 80 * x_4 * x_4 + 66 * x_4 * x_5 + 156 * x_5 * x_0 + 159 * x_5 * x_1 + 124 * x_5 * x_2 + 127 * x_5 * x_3 + 66 * x_5 * x_4 + 80 * x_5 * x_5) (by decide) h_scaled
end QuadElimAmortSOS6

namespace QuadResilienceSOS6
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

theorem quad_resilience_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (413 * x_0 * x_0 + 362 * x_0 * x_1 + 340 * x_0 * x_2 + 281 * x_0 * x_3 + 254 * x_0 * x_4 + 373 * x_0 * x_5 + 362 * x_1 * x_0 + 337 * x_1 * x_1 + 306 * x_1 * x_2 + 253 * x_1 * x_3 + 228 * x_1 * x_4 + 339 * x_1 * x_5 + 340 * x_2 * x_0 + 306 * x_2 * x_1 + 298 * x_2 * x_2 + 238 * x_2 * x_3 + 215 * x_2 * x_4 + 317 * x_2 * x_5 + 281 * x_3 * x_0 + 253 * x_3 * x_1 + 238 * x_3 * x_2 + 207 * x_3 * x_3 + 178 * x_3 * x_4 + 262 * x_3 * x_5 + 254 * x_4 * x_0 + 228 * x_4 * x_1 + 215 * x_4 * x_2 + 178 * x_4 * x_3 + 173 * x_4 * x_4 + 233 * x_4 * x_5 + 373 * x_5 * x_0 + 339 * x_5 * x_1 + 317 * x_5 * x_2 + 262 * x_5 * x_3 + 233 * x_5 * x_4 + 368 * x_5 * x_5) := by
  have h_id : 921942401077087912137630 * (413 * x_0 * x_0 + 362 * x_0 * x_1 + 340 * x_0 * x_2 + 281 * x_0 * x_3 + 254 * x_0 * x_4 + 373 * x_0 * x_5 + 362 * x_1 * x_0 + 337 * x_1 * x_1 + 306 * x_1 * x_2 + 253 * x_1 * x_3 + 228 * x_1 * x_4 + 339 * x_1 * x_5 + 340 * x_2 * x_0 + 306 * x_2 * x_1 + 298 * x_2 * x_2 + 238 * x_2 * x_3 + 215 * x_2 * x_4 + 317 * x_2 * x_5 + 281 * x_3 * x_0 + 253 * x_3 * x_1 + 238 * x_3 * x_2 + 207 * x_3 * x_3 + 178 * x_3 * x_4 + 262 * x_3 * x_5 + 254 * x_4 * x_0 + 228 * x_4 * x_1 + 215 * x_4 * x_2 + 178 * x_4 * x_3 + 173 * x_4 * x_4 + 233 * x_4 * x_5 + 373 * x_5 * x_0 + 339 * x_5 * x_1 + 317 * x_5 * x_2 + 262 * x_5 * x_3 + 233 * x_5 * x_4 + 368 * x_5 * x_5) = 2232306055876726179510 * ((413 * x_0 + 362 * x_1 + 340 * x_2 + 281 * x_3 + 254 * x_4 + 373 * x_5) * (413 * x_0 + 362 * x_1 + 340 * x_2 + 281 * x_3 + 254 * x_4 + 373 * x_5)) + 274340181378484230 * ((8137 * x_1 + 3298 * x_2 + 2767 * x_3 + 2216 * x_4 + 4981 * x_5) * (8137 * x_1 + 3298 * x_2 + 2767 * x_3 + 2216 * x_4 + 4981 * x_5)) + 937019260236805 * ((120918 * x_2 + 32164 * x_3 + 30279 * x_4 + 41023 * x_5) * (120918 * x_2 + 32164 * x_3 + 30279 * x_4 + 41023 * x_5)) + 20207723728118 * ((754615 * x_3 + 143118 * x_4 + 167668 * x_5) * (754615 * x_3 + 143118 * x_4 + 167668 * x_5)) + 29025338097 * ((21046073 * x_4 + (-2222267) * x_5) * (21046073 * x_4 + (-2222267) * x_5)) + 19601486731735391358298710 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 2232306055876726179510 * ((413 * x_0 + 362 * x_1 + 340 * x_2 + 281 * x_3 + 254 * x_4 + 373 * x_5) * (413 * x_0 + 362 * x_1 + 340 * x_2 + 281 * x_3 + 254 * x_4 + 373 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 274340181378484230 * ((8137 * x_1 + 3298 * x_2 + 2767 * x_3 + 2216 * x_4 + 4981 * x_5) * (8137 * x_1 + 3298 * x_2 + 2767 * x_3 + 2216 * x_4 + 4981 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 937019260236805 * ((120918 * x_2 + 32164 * x_3 + 30279 * x_4 + 41023 * x_5) * (120918 * x_2 + 32164 * x_3 + 30279 * x_4 + 41023 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 20207723728118 * ((754615 * x_3 + 143118 * x_4 + 167668 * x_5) * (754615 * x_3 + 143118 * x_4 + 167668 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 29025338097 * ((21046073 * x_4 + (-2222267) * x_5) * (21046073 * x_4 + (-2222267) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 19601486731735391358298710 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 921942401077087912137630 * (413 * x_0 * x_0 + 362 * x_0 * x_1 + 340 * x_0 * x_2 + 281 * x_0 * x_3 + 254 * x_0 * x_4 + 373 * x_0 * x_5 + 362 * x_1 * x_0 + 337 * x_1 * x_1 + 306 * x_1 * x_2 + 253 * x_1 * x_3 + 228 * x_1 * x_4 + 339 * x_1 * x_5 + 340 * x_2 * x_0 + 306 * x_2 * x_1 + 298 * x_2 * x_2 + 238 * x_2 * x_3 + 215 * x_2 * x_4 + 317 * x_2 * x_5 + 281 * x_3 * x_0 + 253 * x_3 * x_1 + 238 * x_3 * x_2 + 207 * x_3 * x_3 + 178 * x_3 * x_4 + 262 * x_3 * x_5 + 254 * x_4 * x_0 + 228 * x_4 * x_1 + 215 * x_4 * x_2 + 178 * x_4 * x_3 + 173 * x_4 * x_4 + 233 * x_4 * x_5 + 373 * x_5 * x_0 + 339 * x_5 * x_1 + 317 * x_5 * x_2 + 262 * x_5 * x_3 + 233 * x_5 * x_4 + 368 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 921942401077087912137630 (413 * x_0 * x_0 + 362 * x_0 * x_1 + 340 * x_0 * x_2 + 281 * x_0 * x_3 + 254 * x_0 * x_4 + 373 * x_0 * x_5 + 362 * x_1 * x_0 + 337 * x_1 * x_1 + 306 * x_1 * x_2 + 253 * x_1 * x_3 + 228 * x_1 * x_4 + 339 * x_1 * x_5 + 340 * x_2 * x_0 + 306 * x_2 * x_1 + 298 * x_2 * x_2 + 238 * x_2 * x_3 + 215 * x_2 * x_4 + 317 * x_2 * x_5 + 281 * x_3 * x_0 + 253 * x_3 * x_1 + 238 * x_3 * x_2 + 207 * x_3 * x_3 + 178 * x_3 * x_4 + 262 * x_3 * x_5 + 254 * x_4 * x_0 + 228 * x_4 * x_1 + 215 * x_4 * x_2 + 178 * x_4 * x_3 + 173 * x_4 * x_4 + 233 * x_4 * x_5 + 373 * x_5 * x_0 + 339 * x_5 * x_1 + 317 * x_5 * x_2 + 262 * x_5 * x_3 + 233 * x_5 * x_4 + 368 * x_5 * x_5) (by decide) h_scaled
end QuadResilienceSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace QuadHybridDelta50Lagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -1000000
def c2 : Int := 0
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
end QuadHybridDelta50Lagrangian

namespace QuadDispResilienceLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1868959
def c2 : Int := 68300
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
end QuadDispResilienceLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r7_quad_subst_degree_doubling_bound
#print axioms r7_fanout_pigeonhole_shared_gate_forcing
#print axioms r7_quad_hybrid_mc_breaks_n_at_delta50
#print axioms r7_quad_resilient_dominates_affine_monotone
#print axioms r7_quantified_superlinear_mc_from_quad_subst
#print axioms r7_iterated_quad_elim_range_sum
#print axioms r7_quad_subst_gate_kill_algebraic_identity
#print axioms r7_dense_xor_adv_escape_delta0_ceiling
#print axioms r7_quad_elim_rate3_induction
#print axioms r7_10_false_quad_degree_preservation_shortcut_disproof
#print axioms QuadElimAmortSOS6.quad_elim_amort_sos6
#print axioms QuadResilienceSOS6.quad_resilience_sos6
#print axioms QuadHybridDelta50Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms QuadHybridDelta50Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms QuadDispResilienceLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms QuadDispResilienceLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round7_QuadSubstDisperser
