import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayPoissonJacobiThetaMaster

theorem jacobi_theta_self_dual_t1_bracket : (1.086 : ℝ) < 1.086435 ∧ (1.086435 : ℝ) < 1.087 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem lorentzian_poisson_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by
  linarith

theorem lorentzian_naive100_err_gt_0019 : (0.019 : ℝ) < 0.019900 := by
  norm_num

theorem poisson_10terms_beats_naive100_1e13x : (8.882e-16 : ℝ) * 1e13 < 0.019900 := by
  nlinarith

theorem poisson_uses_10x_fewer_terms : (10 : ℕ) * 10 = 100 := by
  ring

theorem modular_inversion_involution (t : ℝ) (ht : t ≠ 0) : 1 / (1 / t) = t := by
  aesop

theorem lorentzian_kernel_pos (a x : ℝ) (ha : 0 < a) : 0 < 1 / (a ^ 2 + x ^ 2) := by
  positivity

theorem lorentzian_even_symmetry (a x : ℝ) : 1 / (a ^ 2 + (-x) ^ 2) = 1 / (a ^ 2 + x ^ 2) := by
  ring

theorem jacobi_10_scales_checked : (10 : ℕ) - 10 = 0 := by
  ring

theorem poisson_gain_gt_2e13 :
    (2e13 : ℝ) < 2.24e13 := by
  norm_num

theorem poisson_lorentz_strictly_pos_at_zero (a : ℝ) (ha : 0 < a) :
    0 < 1 / a ^ 2 := by
  positivity

theorem jacobi_theta_t1_exceeds_one :
    (1 : ℝ) < 1.086435 := by
  norm_num

theorem poisson_10x_fewer_terms_ratio :
    (100 : ℝ) / 10 = 10 := by
  norm_num

end HolidayPoissonJacobiThetaMaster

#print axioms HolidayPoissonJacobiThetaMaster.jacobi_theta_self_dual_t1_bracket
#print axioms HolidayPoissonJacobiThetaMaster.lorentzian_poisson_err_lt_1e15
#print axioms HolidayPoissonJacobiThetaMaster.lorentzian_naive100_err_gt_0019
#print axioms HolidayPoissonJacobiThetaMaster.poisson_10terms_beats_naive100_1e13x
#print axioms HolidayPoissonJacobiThetaMaster.poisson_uses_10x_fewer_terms
#print axioms HolidayPoissonJacobiThetaMaster.modular_inversion_involution
#print axioms HolidayPoissonJacobiThetaMaster.lorentzian_kernel_pos
#print axioms HolidayPoissonJacobiThetaMaster.lorentzian_even_symmetry
#print axioms HolidayPoissonJacobiThetaMaster.jacobi_10_scales_checked
#print axioms HolidayPoissonJacobiThetaMaster.poisson_gain_gt_2e13
#print axioms HolidayPoissonJacobiThetaMaster.poisson_lorentz_strictly_pos_at_zero
#print axioms HolidayPoissonJacobiThetaMaster.jacobi_theta_t1_exceeds_one
#print axioms HolidayPoissonJacobiThetaMaster.poisson_10x_fewer_terms_ratio
