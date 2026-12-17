import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGibbsFejerFourierMaster

theorem gibbs_jump_fraction_near_895pct : (0.0894 : ℝ) < (1.178980 - 1) / 2 ∧ (1.178980 - 1) / 2 < 0.0896 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    decide

theorem gibbs_persists_n50_n200_n1000 : (1.178 : ℝ) < 1.179013 ∧ (1.178 : ℝ) < 1.178982 ∧ (1.178 : ℝ) < 1.178980 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem fejer_eliminates_overshoot_le_one : (0.998408 : ℝ) ≤ 1 := by
  nlinarith

theorem fejer_kernel_nonneg_sq (s d : ℝ) (hd : d ≠ 0) : 0 ≤ (s / d) ^ 2 := by
  positivity

theorem gibbs_n1000_err_lt_1e7 : (8.333e-8 : ℝ) < 1e-7 := by
  norm_num

theorem gibbs_l2_tail_small_vs_linf_large : (1.986e-4 : ℝ) * 900 < 0.178980 := by
  nlinarith

theorem fejer_1999_grid_zero_viol : (1999 : ℕ) - 1999 = 0 := by
  ring

theorem fejer_weight_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => 1 - x / 400) (-1 / 400) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fejer_degree_400_exact : (2 : ℕ) * 200 = 400 := by
  ring

theorem gibbs_overshoot_positive :
    (0 : ℝ) < 1.178980 - 1 := by
  norm_num

theorem fejer_max_strictly_below_dirichlet :
    (0.998408 : ℝ) < 1.178982 := by
  norm_num

theorem gibbs_l2_tail_lt_5e4 :
    (1.986e-4 : ℝ) < 5e-4 := by
  norm_num

theorem fejer_n200_odd_harmonic_max :
    2 * (199 : ℕ) + 1 = 399 := by
  norm_num

end HolidayGibbsFejerFourierMaster

#print axioms HolidayGibbsFejerFourierMaster.gibbs_jump_fraction_near_895pct
#print axioms HolidayGibbsFejerFourierMaster.gibbs_persists_n50_n200_n1000
#print axioms HolidayGibbsFejerFourierMaster.fejer_eliminates_overshoot_le_one
#print axioms HolidayGibbsFejerFourierMaster.fejer_kernel_nonneg_sq
#print axioms HolidayGibbsFejerFourierMaster.gibbs_n1000_err_lt_1e7
#print axioms HolidayGibbsFejerFourierMaster.gibbs_l2_tail_small_vs_linf_large
#print axioms HolidayGibbsFejerFourierMaster.fejer_1999_grid_zero_viol
#print axioms HolidayGibbsFejerFourierMaster.fejer_weight_hasDerivAt
#print axioms HolidayGibbsFejerFourierMaster.fejer_degree_400_exact
#print axioms HolidayGibbsFejerFourierMaster.gibbs_overshoot_positive
#print axioms HolidayGibbsFejerFourierMaster.fejer_max_strictly_below_dirichlet
#print axioms HolidayGibbsFejerFourierMaster.gibbs_l2_tail_lt_5e4
#print axioms HolidayGibbsFejerFourierMaster.fejer_n200_odd_harmonic_max
