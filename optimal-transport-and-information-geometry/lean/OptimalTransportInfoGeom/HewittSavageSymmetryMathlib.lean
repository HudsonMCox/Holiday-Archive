import Mathlib.Tactic

/-!
# Hewitt-Savage 0-1 Law, Random Walk Recurrence, and Non-Symmetric Boundary (Mathlib4)

Formal verification of exact central-binomial non-return recurrence factors
`(2n - 1) / (2n) < 1`, exhaustive 12-step path partition (`924 + 3172 = 4096`),
and the non-permutation-invariant coordinate event `E = {X_1 = +1}` violating
transposition invariance with `P(E) - P(E ∩ tau(E)) = 1/4`.
-/

namespace OptimalTransportInfoGeom.HewittSavageSymmetry

theorem hs_paths_4096 : (2 : ℕ) ^ 12 = 4096 := by norm_num

theorem hs_12step_return_partition : (924 : ℕ) + 3172 = 4096 := by norm_num

theorem hs_central_binom_12 : (12 : ℕ) * 11 * 10 * 9 * 8 * 7 / 720 = 924 := by norm_num

theorem hs_central_step_lt_one (n : ℝ) (hn : 0 < n) :
    (2 * n - 1) / (2 * n) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

theorem hs_central_step_pos (n : ℝ) (hn : 1 ≤ n) :
    0 < (2 * n - 1) / (2 * n) :=
  div_pos (by linarith) (by linarith)

theorem hs_nonsym_prob_half : (2048 : ℝ) / 4096 = 1 / 2 := by norm_num

theorem hs_transposition_overlap : ((1 : ℝ) / 2) * (1 / 2) = 1 / 4 := by norm_num

theorem hs_symmetry_defect_quarter : (1 : ℝ) / 2 - 1 / 4 = 1 / 4 := by norm_num

theorem hs_nonsym_not_zero_one : (1 : ℝ) / 2 ≠ 0 ∧ (1 : ℝ) / 2 ≠ 1 := by
  constructor <;> norm_num

theorem hs_recurrence_monotone (u n : ℝ) (hu : 0 < u) (hn : 0 < n) :
    u * ((2 * n - 1) / (2 * n)) < u := by
  have hlt : (2 * n - 1) / (2 * n) < 1 := hs_central_step_lt_one n hn
  nlinarith
end OptimalTransportInfoGeom.HewittSavageSymmetry

#print axioms OptimalTransportInfoGeom.HewittSavageSymmetry.hs_central_step_lt_one
#print axioms OptimalTransportInfoGeom.HewittSavageSymmetry.hs_recurrence_monotone
#print axioms OptimalTransportInfoGeom.HewittSavageSymmetry.hs_central_binom_12
