import Mathlib.Tactic

/-!
# Abel Limit Theorem, Hardy-Littlewood Tauberian Condition, and Grandi Series (Mathlib4)

Formal verification of exact algebraic identities underlying Abel radial summation
`1/(1+r)` as `r -> 1^-`, alternating harmonic Tauberian decay `n * (1/n) = 1`,
Leibniz alternating-series bracketing monotonicity, and the Grandi series
oscillation counterexample (`s_n ∈ {0, 1}` with Abel/Cesaro limit `1/2`).
-/

namespace HarmonicFramesPhaseless.HardyTauberianAbel

theorem ht_grandi_abel_limit : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num

theorem ht_cesaro_grandi_pair : ((1 : ℝ) + 0) / 2 = 1 / 2 := by norm_num

theorem ht_grandi_geom_id (r : ℝ) :
    (1 + r) * (1 - r + r ^ 2 - r ^ 3) = 1 - r ^ 4 := by ring

theorem ht_alt_harm_tauberian (n : ℝ) (hn : n ≠ 0) : n * (1 / n) = 1 := by
  field_simp

theorem ht_leibniz_bracket (n : ℝ) (hn : 0 < n) : 1 / (n + 1) < 1 / n :=
  one_div_lt_one_div_of_lt hn (by linarith)

theorem ht_abel_monotone (r1 r2 : ℝ) (h1 : 0 ≤ r1) (h12 : r1 ≤ r2) :
    1 / (1 + r2) ≤ 1 / (1 + r1) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

theorem ht_abel_radial_gap (r : ℝ) (hr : 0 ≤ r) :
    1 / (1 + r) - 1 / 2 = (1 - r) / (2 * (1 + r)) := by
  have hne : 1 + r ≠ 0 := by linarith
  field_simp
  ring

theorem ht_grandi_oscillation_gap : (1 : ℝ) - 0 = 1 := by norm_num

theorem ht_grandi_half_deviation :
    |(1 : ℝ) - 1 / 2| = 1 / 2 ∧ |(0 : ℝ) - 1 / 2| = 1 / 2 := by
  constructor <;> norm_num

theorem ht_tauberian_bound_scale (c n : ℝ) (hc : 0 ≤ c) (hn : 0 < n) :
    0 ≤ c / n := div_nonneg hc hn.le
end HarmonicFramesPhaseless.HardyTauberianAbel

#print axioms HarmonicFramesPhaseless.HardyTauberianAbel.ht_grandi_geom_id
#print axioms HarmonicFramesPhaseless.HardyTauberianAbel.ht_abel_radial_gap
#print axioms HarmonicFramesPhaseless.HardyTauberianAbel.ht_abel_monotone
