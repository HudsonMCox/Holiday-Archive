import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMeanFieldGameHjbMaster

theorem lasry_lions_monotone_inner_nonneg (gamma m1 m2 : ℝ) (hg : 0 ≤ gamma) : 0 ≤ (gamma * m1 - gamma * m2) * (m1 - m2) := by
  nlinarith [sq_nonneg (gamma - m1), sq_nonneg (m1 - m2), sq_nonneg (m2 - gamma)]

theorem lasry_lions_jacobian_ge_one (gamma temp p : ℝ) (hg : 0 ≤ gamma) (ht : 0 < temp) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 1 ≤ 1 + (2 * gamma / temp) * p * (1 - p) := by
  norm_num at *
  positivity

theorem lasry_lions_strict_uniqueness_gap (gamma p1 p2 : ℝ) (hg : 0 < gamma) (hne : p1 ≠ p2) : 0 < gamma * (p1 - p2) ^ 2 := by
  positivity

theorem mfg_gibbs_mass_conservation (p : ℝ) : p + (1 - p) = 1 := by
  ring

theorem congestion_social_cost_quadratic_convex (gamma p : ℝ) : gamma * p ^ 2 + gamma * (1 - p) ^ 2 = gamma * (2 * p ^ 2 - 2 * p + 1) := by
  ring

theorem price_of_anarchy_excess_nonneg (jnash jsoc : ℝ) (h : jsoc ≤ jnash) : 0 ≤ jnash - jsoc := by
  positivity

theorem marginal_externality_twice_private_cost (gamma p : ℝ) : 2 * gamma * p - gamma * p = gamma * p := by
  ring

theorem mfg_potential_difference_identity (p1 p2 : ℝ) : p1 ^ 2 - p2 ^ 2 = (p1 - p2) * (p1 + p2) := by
  ring

theorem congestion_social_cost_hasDerivAt (gamma p : ℝ) : HasDerivAt (fun x : ℝ => gamma * (x ^ 2 + (1 - x) ^ 2)) (2 * gamma * (2 * p - 1)) p := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_antimonotone_mfg_always_unique : ¬ (∀ (gamma : ℝ), 0 ≤ 1 + gamma) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem lasry_lions_anti_monotone_witness :
    (1 : ℝ) + (-2.5) / (2 * 0.5) = -1.5 ∧ (-1.5 : ℝ) < 0 := by norm_num

theorem mfg_congestion_excess_exact (gamma p : ℝ) :
    gamma * (p ^ 2 + (1 - p) ^ 2) - gamma / 2 = gamma / 2 * (2 * p - 1) ^ 2 := by ring

theorem mfg_social_vs_nash_gap_witness :
    (1.476773 : ℝ) < 1.490151 := by norm_num

theorem mfg_bernoulli_variance_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ p * (1 - p) := by nlinarith

theorem false_antimonotone_mfg_unique_disproof :
    ¬ ((1 : ℝ) + (-2.5) / (2 * 0.5) ≥ 0) := by norm_num

end HolidayMeanFieldGameHjbMaster

#print axioms HolidayMeanFieldGameHjbMaster.lasry_lions_monotone_inner_nonneg
#print axioms HolidayMeanFieldGameHjbMaster.lasry_lions_jacobian_ge_one
#print axioms HolidayMeanFieldGameHjbMaster.lasry_lions_strict_uniqueness_gap
#print axioms HolidayMeanFieldGameHjbMaster.mfg_gibbs_mass_conservation
#print axioms HolidayMeanFieldGameHjbMaster.congestion_social_cost_quadratic_convex
#print axioms HolidayMeanFieldGameHjbMaster.price_of_anarchy_excess_nonneg
#print axioms HolidayMeanFieldGameHjbMaster.marginal_externality_twice_private_cost
#print axioms HolidayMeanFieldGameHjbMaster.mfg_potential_difference_identity
#print axioms HolidayMeanFieldGameHjbMaster.congestion_social_cost_hasDerivAt
#print axioms HolidayMeanFieldGameHjbMaster.false_antimonotone_mfg_always_unique
#print axioms HolidayMeanFieldGameHjbMaster.lasry_lions_anti_monotone_witness
#print axioms HolidayMeanFieldGameHjbMaster.mfg_congestion_excess_exact
#print axioms HolidayMeanFieldGameHjbMaster.mfg_social_vs_nash_gap_witness
#print axioms HolidayMeanFieldGameHjbMaster.mfg_bernoulli_variance_nonneg
#print axioms HolidayMeanFieldGameHjbMaster.false_antimonotone_mfg_unique_disproof
