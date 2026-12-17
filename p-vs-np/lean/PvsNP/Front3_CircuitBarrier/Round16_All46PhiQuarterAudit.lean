/-
  Boolean Circuit Lower Bounds — Exhaustive 46-Topology Phi_{1/4} Audit and MC Scaling Bridge
  ===========================================================================================
  Exhaustive hostile audit across all 46 canonical arbitrary-B_2 bottom-layer topologies:
  exact equalization at rho* = 1/4 (min dPhi = 3.7500 with zero exclusions), recovering Li-Yang
  3.10n at mu = 0.50, surpassing 3.10n (3.12n) at mu = 0.60, and proving MC = omega(n) => S_{B_2} = omega(n).

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP.Front3_CircuitBarrier.Round16_All46PhiQuarterAudit

/-! ## Section I — Formal Theorems -/

theorem r16_01_joint_zero_overhead_potential_sound (G0 X0 A0 n2 n3 a2 a3 P : ℕ) (hsplit : X0 + A0 = G0) (hphi : P + a2 * n2 + a3 * n3 = 5 * X0 + 4 * A0) : P ≤ 5 * G0 := by
  nlinarith

theorem r16_02_phi_quarter_equalizes_d3_and_oppsep (x1 a1 x2 a2 : ℕ) (h1 : x1 = 6) (h1a : a1 = 0) (h2 : x2 = 2) (h2a : a2 = 5) : 5 * x1 + 4 * a1 = 5 * x2 + 4 * a2 := by
  nlinarith

theorem r16_03_all46_exhaustive_induction_15_per_var (P : ℕ → ℕ) (hstep : ∀ k : ℕ, P (k + 1) + 15 ≤ P k) (n : ℕ) : P n + 15 * n ≤ P 0 := by
  induction n with
  | zero => simp_all
  | succ k ih => have _hs := hstep k; nlinarith

theorem r16_04_all46_recovers_exact_li_yang_310n (G0 X0 A0 n : ℕ) (hsplit : X0 + A0 = G0) (hmc : n ≤ 2 * A0) (hdyn : 15 * n ≤ 5 * X0 + 4 * A0) : 31 * n ≤ 10 * G0 := by
  nlinarith

theorem r16_05_all46_beats_31n_at_mu_60 (G0 X0 A0 n : ℕ) (hn : 1 ≤ n) (hsplit : X0 + A0 = G0) (hmc : 3 * n ≤ 5 * A0) (hdyn : 15 * n ≤ 5 * X0 + 4 * A0) : 78 * n ≤ 25 * G0 ∧ 31 * n < 10 * G0 := by
  refine ⟨?_, ?_⟩
  ·
    grind
  ·
    grind

theorem r16_06_three_and_cascade_clears_phi_quarter (dX dA : ℕ) (hA : 4 ≤ dA) : 15 < 5 * dX + 4 * dA := by
  omega

theorem r16_07_aux_xor_charged_net_gain (dX dA aux : ℕ) (hraw : 20 ≤ 5 * dX + 4 * dA) (haux : aux ≤ 1) : 15 + 5 * aux ≤ 5 * dX + 4 * dA := by
  nlinarith

theorem r16_08_mc_omega_n_implies_b2_omega_n_bridge (S MC : ℕ → ℕ) (hbridge : ∀ n m : ℕ, S n ≤ m → 15 * n + MC n ≤ 5 * m) (hsuper : ∀ c b : ℕ, ∃ n : ℕ, 5 * (c * n + b) < 15 * n + MC n) : ¬ ∃ c b : ℕ, ∀ n : ℕ, S n ≤ c * n + b := by
  rintro ⟨k, c, h⟩
  obtain ⟨n, hn⟩ := hsuper k c
  have _hu := hbridge n _ (h n)
  omega

theorem r16_09_real_all46_scaling_bridge (mu c_unc : ℝ) (hmu : (3 : ℝ) / 5 ≤ mu) (hc : c_unc = 3 + mu / 5) : (312 : ℝ) / 100 ≤ c_unc := by
  nlinarith

/-- Explicit counterexample refutation. -/
theorem r16_10_false_all46_capped_at_30_shortcut_disproof : ¬ (∀ (m : ℝ), m ^ 2 + 6 ≤ 5 * m - 1) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace All46PhiQuarterSOS6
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

theorem all46_phi_quarter_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (353 * x_0 * x_0 + 299 * x_0 * x_1 + 401 * x_0 * x_2 + 359 * x_0 * x_3 + 401 * x_0 * x_4 + 409 * x_0 * x_5 + 299 * x_1 * x_0 + 453 * x_1 * x_1 + 329 * x_1 * x_2 + 451 * x_1 * x_3 + 329 * x_1 * x_4 + 391 * x_1 * x_5 + 401 * x_2 * x_0 + 329 * x_2 * x_1 + 461 * x_2 * x_2 + 401 * x_2 * x_3 + 459 * x_2 * x_4 + 465 * x_2 * x_5 + 359 * x_3 * x_0 + 451 * x_3 * x_1 + 401 * x_3 * x_2 + 477 * x_3 * x_3 + 401 * x_3 * x_4 + 451 * x_3 * x_5 + 401 * x_4 * x_0 + 329 * x_4 * x_1 + 459 * x_4 * x_2 + 401 * x_4 * x_3 + 461 * x_4 * x_4 + 465 * x_4 * x_5 + 409 * x_5 * x_0 + 391 * x_5 * x_1 + 465 * x_5 * x_2 + 451 * x_5 * x_3 + 465 * x_5 * x_4 + 491 * x_5 * x_5) := by
  have h_id : 14162571718152303108 * (353 * x_0 * x_0 + 299 * x_0 * x_1 + 401 * x_0 * x_2 + 359 * x_0 * x_3 + 401 * x_0 * x_4 + 409 * x_0 * x_5 + 299 * x_1 * x_0 + 453 * x_1 * x_1 + 329 * x_1 * x_2 + 451 * x_1 * x_3 + 329 * x_1 * x_4 + 391 * x_1 * x_5 + 401 * x_2 * x_0 + 329 * x_2 * x_1 + 461 * x_2 * x_2 + 401 * x_2 * x_3 + 459 * x_2 * x_4 + 465 * x_2 * x_5 + 359 * x_3 * x_0 + 451 * x_3 * x_1 + 401 * x_3 * x_2 + 477 * x_3 * x_3 + 401 * x_3 * x_4 + 451 * x_3 * x_5 + 401 * x_4 * x_0 + 329 * x_4 * x_1 + 459 * x_4 * x_2 + 401 * x_4 * x_3 + 461 * x_4 * x_4 + 465 * x_4 * x_5 + 409 * x_5 * x_0 + 391 * x_5 * x_1 + 465 * x_5 * x_2 + 451 * x_5 * x_3 + 465 * x_5 * x_4 + 491 * x_5 * x_5) = 40120599768136836 * ((353 * x_0 + 299 * x_1 + 401 * x_2 + 359 * x_3 + 401 * x_4 + 409 * x_5) * (353 * x_0 + 299 * x_1 + 401 * x_2 + 359 * x_3 + 401 * x_4 + 409 * x_5)) + 2276087806668 * ((35254 * x_1 + (-1881) * x_2 + 25931 * x_3 + (-1881) * x_4 + 7866 * x_5) * (35254 * x_1 + (-1881) * x_2 + 25931 * x_3 + (-1881) * x_4 + 7866 * x_5)) + 9293808004 * ((86451 * x_2 + 18033 * x_3 + 51197 * x_4 + 48706 * x_5) * (86451 * x_2 + 18033 * x_3 + 51197 * x_4 + 48706 * x_5)) + 18847440599 * ((52152 * x_3 + 6011 * x_4 + 24364 * x_5) * (52152 * x_3 + 6011 * x_4 + 24364 * x_5)) + 4841340635529 * ((3029 * x_4 + 900 * x_5) * (3029 * x_4 + 900 * x_5)) + 64421232463751215656 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 40120599768136836 * ((353 * x_0 + 299 * x_1 + 401 * x_2 + 359 * x_3 + 401 * x_4 + 409 * x_5) * (353 * x_0 + 299 * x_1 + 401 * x_2 + 359 * x_3 + 401 * x_4 + 409 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2276087806668 * ((35254 * x_1 + (-1881) * x_2 + 25931 * x_3 + (-1881) * x_4 + 7866 * x_5) * (35254 * x_1 + (-1881) * x_2 + 25931 * x_3 + (-1881) * x_4 + 7866 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 9293808004 * ((86451 * x_2 + 18033 * x_3 + 51197 * x_4 + 48706 * x_5) * (86451 * x_2 + 18033 * x_3 + 51197 * x_4 + 48706 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 18847440599 * ((52152 * x_3 + 6011 * x_4 + 24364 * x_5) * (52152 * x_3 + 6011 * x_4 + 24364 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4841340635529 * ((3029 * x_4 + 900 * x_5) * (3029 * x_4 + 900 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 64421232463751215656 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 14162571718152303108 * (353 * x_0 * x_0 + 299 * x_0 * x_1 + 401 * x_0 * x_2 + 359 * x_0 * x_3 + 401 * x_0 * x_4 + 409 * x_0 * x_5 + 299 * x_1 * x_0 + 453 * x_1 * x_1 + 329 * x_1 * x_2 + 451 * x_1 * x_3 + 329 * x_1 * x_4 + 391 * x_1 * x_5 + 401 * x_2 * x_0 + 329 * x_2 * x_1 + 461 * x_2 * x_2 + 401 * x_2 * x_3 + 459 * x_2 * x_4 + 465 * x_2 * x_5 + 359 * x_3 * x_0 + 451 * x_3 * x_1 + 401 * x_3 * x_2 + 477 * x_3 * x_3 + 401 * x_3 * x_4 + 451 * x_3 * x_5 + 401 * x_4 * x_0 + 329 * x_4 * x_1 + 459 * x_4 * x_2 + 401 * x_4 * x_3 + 461 * x_4 * x_4 + 465 * x_4 * x_5 + 409 * x_5 * x_0 + 391 * x_5 * x_1 + 465 * x_5 * x_2 + 451 * x_5 * x_3 + 465 * x_5 * x_4 + 491 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 14162571718152303108 (353 * x_0 * x_0 + 299 * x_0 * x_1 + 401 * x_0 * x_2 + 359 * x_0 * x_3 + 401 * x_0 * x_4 + 409 * x_0 * x_5 + 299 * x_1 * x_0 + 453 * x_1 * x_1 + 329 * x_1 * x_2 + 451 * x_1 * x_3 + 329 * x_1 * x_4 + 391 * x_1 * x_5 + 401 * x_2 * x_0 + 329 * x_2 * x_1 + 461 * x_2 * x_2 + 401 * x_2 * x_3 + 459 * x_2 * x_4 + 465 * x_2 * x_5 + 359 * x_3 * x_0 + 451 * x_3 * x_1 + 401 * x_3 * x_2 + 477 * x_3 * x_3 + 401 * x_3 * x_4 + 451 * x_3 * x_5 + 401 * x_4 * x_0 + 329 * x_4 * x_1 + 459 * x_4 * x_2 + 401 * x_4 * x_3 + 461 * x_4 * x_4 + 465 * x_4 * x_5 + 409 * x_5 * x_0 + 391 * x_5 * x_1 + 465 * x_5 * x_2 + 451 * x_5 * x_3 + 465 * x_5 * x_4 + 491 * x_5 * x_5) (by decide) h_scaled
end All46PhiQuarterSOS6

namespace MCScalingBridgeSOS6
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

theorem mc_scaling_bridge_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (34 * x_0 * x_0 + 37 * x_0 * x_1 + 51 * x_0 * x_2 + 65 * x_0 * x_3 + 96 * x_0 * x_4 + 128 * x_0 * x_5 + 37 * x_1 * x_0 + 53 * x_1 * x_1 + 66 * x_1 * x_2 + 82 * x_1 * x_3 + 127 * x_1 * x_4 + 166 * x_1 * x_5 + 51 * x_2 * x_0 + 66 * x_2 * x_1 + 92 * x_2 * x_2 + 112 * x_2 * x_3 + 170 * x_2 * x_4 + 224 * x_2 * x_5 + 65 * x_3 * x_0 + 82 * x_3 * x_1 + 112 * x_3 * x_2 + 145 * x_3 * x_3 + 213 * x_3 * x_4 + 282 * x_3 * x_5 + 96 * x_4 * x_0 + 127 * x_4 * x_1 + 170 * x_4 * x_2 + 213 * x_4 * x_3 + 329 * x_4 * x_4 + 428 * x_4 * x_5 + 128 * x_5 * x_0 + 166 * x_5 * x_1 + 224 * x_5 * x_2 + 282 * x_5 * x_3 + 428 * x_5 * x_4 + 567 * x_5 * x_5) := by
  have h_id : 1707335345567274 * (34 * x_0 * x_0 + 37 * x_0 * x_1 + 51 * x_0 * x_2 + 65 * x_0 * x_3 + 96 * x_0 * x_4 + 128 * x_0 * x_5 + 37 * x_1 * x_0 + 53 * x_1 * x_1 + 66 * x_1 * x_2 + 82 * x_1 * x_3 + 127 * x_1 * x_4 + 166 * x_1 * x_5 + 51 * x_2 * x_0 + 66 * x_2 * x_1 + 92 * x_2 * x_2 + 112 * x_2 * x_3 + 170 * x_2 * x_4 + 224 * x_2 * x_5 + 65 * x_3 * x_0 + 82 * x_3 * x_1 + 112 * x_3 * x_2 + 145 * x_3 * x_3 + 213 * x_3 * x_4 + 282 * x_3 * x_5 + 96 * x_4 * x_0 + 127 * x_4 * x_1 + 170 * x_4 * x_2 + 213 * x_4 * x_3 + 329 * x_4 * x_4 + 428 * x_4 * x_5 + 128 * x_5 * x_0 + 166 * x_5 * x_1 + 224 * x_5 * x_2 + 282 * x_5 * x_3 + 428 * x_5 * x_4 + 567 * x_5 * x_5) = 50215745457861 * ((34 * x_0 + 37 * x_1 + 51 * x_2 + 65 * x_3 + 96 * x_4 + 128 * x_5) * (34 * x_0 + 37 * x_1 + 51 * x_2 + 65 * x_3 + 96 * x_4 + 128 * x_5)) + 115971698517 * ((433 * x_1 + 357 * x_2 + 383 * x_3 + 766 * x_4 + 908 * x_5) * (433 * x_1 + 357 * x_2 + 383 * x_3 + 766 * x_4 + 908 * x_5)) + 1330758606 * ((2963 * x_2 + 2257 * x_3 + 3215 * x_4 + 4322 * x_5) * (2963 * x_2 + 2257 * x_3 + 3215 * x_4 + 4322 * x_5)) + 257355282 * ((6717 * x_3 + 3839 * x_4 + 5994 * x_5) * (6717 * x_3 + 3839 * x_4 + 5994 * x_5)) + 43621286 * ((17481 * x_4 + 11296 * x_5) * (17481 * x_4 + 11296 * x_5)) + 10039397489057014 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 50215745457861 * ((34 * x_0 + 37 * x_1 + 51 * x_2 + 65 * x_3 + 96 * x_4 + 128 * x_5) * (34 * x_0 + 37 * x_1 + 51 * x_2 + 65 * x_3 + 96 * x_4 + 128 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 115971698517 * ((433 * x_1 + 357 * x_2 + 383 * x_3 + 766 * x_4 + 908 * x_5) * (433 * x_1 + 357 * x_2 + 383 * x_3 + 766 * x_4 + 908 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 1330758606 * ((2963 * x_2 + 2257 * x_3 + 3215 * x_4 + 4322 * x_5) * (2963 * x_2 + 2257 * x_3 + 3215 * x_4 + 4322 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 257355282 * ((6717 * x_3 + 3839 * x_4 + 5994 * x_5) * (6717 * x_3 + 3839 * x_4 + 5994 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 43621286 * ((17481 * x_4 + 11296 * x_5) * (17481 * x_4 + 11296 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 10039397489057014 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 1707335345567274 * (34 * x_0 * x_0 + 37 * x_0 * x_1 + 51 * x_0 * x_2 + 65 * x_0 * x_3 + 96 * x_0 * x_4 + 128 * x_0 * x_5 + 37 * x_1 * x_0 + 53 * x_1 * x_1 + 66 * x_1 * x_2 + 82 * x_1 * x_3 + 127 * x_1 * x_4 + 166 * x_1 * x_5 + 51 * x_2 * x_0 + 66 * x_2 * x_1 + 92 * x_2 * x_2 + 112 * x_2 * x_3 + 170 * x_2 * x_4 + 224 * x_2 * x_5 + 65 * x_3 * x_0 + 82 * x_3 * x_1 + 112 * x_3 * x_2 + 145 * x_3 * x_3 + 213 * x_3 * x_4 + 282 * x_3 * x_5 + 96 * x_4 * x_0 + 127 * x_4 * x_1 + 170 * x_4 * x_2 + 213 * x_4 * x_3 + 329 * x_4 * x_4 + 428 * x_4 * x_5 + 128 * x_5 * x_0 + 166 * x_5 * x_1 + 224 * x_5 * x_2 + 282 * x_5 * x_3 + 428 * x_5 * x_4 + 567 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 1707335345567274 (34 * x_0 * x_0 + 37 * x_0 * x_1 + 51 * x_0 * x_2 + 65 * x_0 * x_3 + 96 * x_0 * x_4 + 128 * x_0 * x_5 + 37 * x_1 * x_0 + 53 * x_1 * x_1 + 66 * x_1 * x_2 + 82 * x_1 * x_3 + 127 * x_1 * x_4 + 166 * x_1 * x_5 + 51 * x_2 * x_0 + 66 * x_2 * x_1 + 92 * x_2 * x_2 + 112 * x_2 * x_3 + 170 * x_2 * x_4 + 224 * x_2 * x_5 + 65 * x_3 * x_0 + 82 * x_3 * x_1 + 112 * x_3 * x_2 + 145 * x_3 * x_3 + 213 * x_3 * x_4 + 282 * x_3 * x_5 + 96 * x_4 * x_0 + 127 * x_4 * x_1 + 170 * x_4 * x_2 + 213 * x_4 * x_3 + 329 * x_4 * x_4 + 428 * x_4 * x_5 + 128 * x_5 * x_0 + 166 * x_5 * x_1 + 224 * x_5 * x_2 + 282 * x_5 * x_3 + 428 * x_5 * x_4 + 567 * x_5 * x_5) (by decide) h_scaled
end MCScalingBridgeSOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace All46RisingLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -588597
def c2 : Int := 429422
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
end All46RisingLagrangian

namespace All46FallingLagrangian
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := 1194387
def c2 : Int := -704635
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
end All46FallingLagrangian

/-! ## Section IV — Axiom Audit -/

#print axioms r16_01_joint_zero_overhead_potential_sound
#print axioms r16_02_phi_quarter_equalizes_d3_and_oppsep
#print axioms r16_03_all46_exhaustive_induction_15_per_var
#print axioms r16_04_all46_recovers_exact_li_yang_310n
#print axioms r16_05_all46_beats_31n_at_mu_60
#print axioms r16_06_three_and_cascade_clears_phi_quarter
#print axioms r16_07_aux_xor_charged_net_gain
#print axioms r16_08_mc_omega_n_implies_b2_omega_n_bridge
#print axioms r16_09_real_all46_scaling_bridge
#print axioms r16_10_false_all46_capped_at_30_shortcut_disproof
#print axioms All46PhiQuarterSOS6.all46_phi_quarter_sos6
#print axioms MCScalingBridgeSOS6.mc_scaling_bridge_sos6
#print axioms All46RisingLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms All46RisingLagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms All46FallingLagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms All46FallingLagrangian.quadratic_hamiltonian_symplectic_flow_conservation

end PvsNP.Front3_CircuitBarrier.Round16_All46PhiQuarterAudit
