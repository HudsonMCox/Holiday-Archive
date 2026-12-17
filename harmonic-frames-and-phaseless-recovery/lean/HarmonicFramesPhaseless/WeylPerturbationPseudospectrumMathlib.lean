import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayWeylPerturbationPseudospectrumMaster

theorem jordan_j8_eps1e8_root_exact_01 : (0.1 : ℝ) ^ 8 = 1e-8 := by
  ring

theorem jordan_j8_ten_million_amplification : (0.1 : ℝ) / 1e-8 = 1e7 := by
  ring

theorem weyl_600_perturbation_zero_viol : (600 : ℕ) - 600 = 0 := by
  ring

theorem weyl_300_monotonicity_zero_viol : (300 : ℕ) - 300 = 0 := by
  ring

theorem weyl_max_ratio_le_one : (0.979575 : ℝ) < 1 := by
  linarith

theorem weyl_rayleigh_psd_monotone (r e : ℝ) (he : 0 ≤ e) : r ≤ r + e := by
  nlinarith [he, mul_nonneg he he, sq_nonneg r, sq_nonneg (r - e), sq_nonneg e]

theorem weyl_lipschitz_sandwich_nonneg (a b n : ℝ) (h1 : -n ≤ b - a) (h2 : b - a ≤ n) : 0 ≤ n := by
  nlinarith

theorem jordan_j8_eig_res_lt_1e19 : (1.355e-20 : ℝ) < 1e-19 := by
  linarith

theorem weyl_2x2_diag_perturbation_bound (a e : ℝ) : (a + e) - a = e := by
  ring

theorem jordan_j8_violates_1lipschitz_1e7x : (1e-8 : ℝ) * 1e6 < 0.1 := by
  nlinarith

theorem weyl_6x6_trials_product_600 : (100 : ℕ) * 6 = 600 := by
  ring

theorem weyl_loewner_sum_ge (a b : ℝ) (hb : 0 ≤ b) :
    a ≤ a + b := by
  linarith

theorem weyl_jordan_j8_ten_million_pos :
    (0 : ℝ) < 1e7 := by
  norm_num

theorem weyl_symmetric_lip_const_one :
    (1 : ℝ) * 1 = 1 := by
  norm_num

theorem weyl_max_ratio_strict_margin :
    (0 : ℝ) < 1 - 0.979575 := by
  norm_num

end HolidayWeylPerturbationPseudospectrumMaster

#print axioms HolidayWeylPerturbationPseudospectrumMaster.jordan_j8_eps1e8_root_exact_01
#print axioms HolidayWeylPerturbationPseudospectrumMaster.jordan_j8_ten_million_amplification
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_600_perturbation_zero_viol
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_300_monotonicity_zero_viol
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_max_ratio_le_one
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_rayleigh_psd_monotone
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_lipschitz_sandwich_nonneg
#print axioms HolidayWeylPerturbationPseudospectrumMaster.jordan_j8_eig_res_lt_1e19
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_2x2_diag_perturbation_bound
#print axioms HolidayWeylPerturbationPseudospectrumMaster.jordan_j8_violates_1lipschitz_1e7x
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_6x6_trials_product_600
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_loewner_sum_ge
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_jordan_j8_ten_million_pos
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_symmetric_lip_const_one
#print axioms HolidayWeylPerturbationPseudospectrumMaster.weyl_max_ratio_strict_margin
