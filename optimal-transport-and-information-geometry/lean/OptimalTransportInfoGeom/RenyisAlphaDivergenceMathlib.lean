import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Rényi Alpha-Divergence Properties and Chi-Squared Relations (Mathlib4)

Formal verification of exact probability-simplex identities, Pearson chi-squared
connections at order `alpha = 2`, non-negativity of chi-squared divergence terms,
and exact asymmetry identities between forward and reverse order-2 divergences.
-/

namespace OptimalTransportInfoGeom.RenyisAlphaDivergence

theorem rn_p_simplex_sum : (1 : ℝ) / 2 + 1 / 4 + 1 / 5 + 1 / 20 = 1 := by norm_num

theorem rn_q_simplex_sum : (1 : ℝ) / 4 + 1 / 4 + 1 / 4 + 1 / 4 = 1 := by norm_num

theorem rn_chi2_one_plus_exact :
    4 * ((1 / 2 : ℝ) ^ 2 + (1 / 4) ^ 2 + (1 / 5) ^ 2 + (1 / 20) ^ 2) = 71 / 50 := by norm_num

theorem rn_chi2_exact :
    ((1 / 2 - 1 / 4 : ℝ) ^ 2 + (1 / 4 - 1 / 4) ^ 2 + (1 / 5 - 1 / 4) ^ 2 +
      (1 / 20 - 1 / 4) ^ 2) / (1 / 4) = 21 / 50 := by norm_num

theorem rn_rev_d2_ratio_exact : (1 / 16 : ℝ) * (2 + 4 + 5 + 20) = 31 / 16 := by norm_num

theorem rn_d2_asymmetry_gap : (31 : ℝ) / 16 - 71 / 50 = 207 / 400 := by norm_num

theorem rn_chi2_nonneg_term (p q : ℝ) (hq : 0 < q) :
    0 ≤ (p - q) ^ 2 / q := div_nonneg (sq_nonneg (p - q)) (le_of_lt hq)

theorem rn_chi2_expansion (p q : ℝ) (hq : q ≠ 0) :
    (p - q) ^ 2 / q = p ^ 2 / q - 2 * p + q := by
  field_simp
  ring

theorem rn_cauchy_schwarz_bhattacharyya (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * Real.sqrt (p * q) ≤ p + q := by
  have h1 : 0 ≤ (Real.sqrt p - Real.sqrt q) ^ 2 := sq_nonneg _
  have h2 : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q := Real.sqrt_mul hp q
  rw [h2]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
end OptimalTransportInfoGeom.RenyisAlphaDivergence

#print axioms OptimalTransportInfoGeom.RenyisAlphaDivergence.rn_chi2_nonneg_term
#print axioms OptimalTransportInfoGeom.RenyisAlphaDivergence.rn_chi2_expansion
#print axioms OptimalTransportInfoGeom.RenyisAlphaDivergence.rn_cauchy_schwarz_bhattacharyya
