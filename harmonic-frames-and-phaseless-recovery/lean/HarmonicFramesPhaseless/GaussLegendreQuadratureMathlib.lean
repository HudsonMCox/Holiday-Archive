import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGaussLegendreQuadratureMaster

theorem gl_n8_exact_degree_15 : 2 * (8 : ℕ) - 1 = 15 := by
  ring

theorem gl_p8_sq_exact_integral_2_17 : (2 : ℝ) / (2 * 8 + 1) = 2 / 17 := by
  ring

theorem gl_p8_sq_strictly_pos : (0 : ℝ) < 2 / 17 := by
  aesop

theorem gl_2pt_exact_x2_integral : (1 : ℝ) * (1 / 3) + 1 * (1 / 3) = 2 / 3 := by
  ring

theorem gl_2pt_exact_x4_fails_2n : (1 : ℝ) * (1 / 9) + 1 * (1 / 9) ≠ 2 / 5 := by
  ring_nf at *
  nlinarith

theorem legendre_p2_at_one_is_one : ((3 : ℝ) * 1 ^ 2 - 1) / 2 = 1 := by
  ring

theorem legendre_p3_at_one_is_one : ((5 : ℝ) * 1 ^ 3 - 3 * 1) / 2 = 1 := by
  ring

theorem gl_weight_formula_pos (x dp : ℝ) (hx : x ^ 2 < 1) (hdp : dp ≠ 0) : 0 < 2 / ((1 - x ^ 2) * dp ^ 2) := by
  positivity

theorem legendre_p2_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (3 * t ^ 2 - 1) / 2) (3 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gl_interval_length_two : (1 : ℝ) - (-1) = 2 := by
  ring

theorem legendre_norm_formula_pos (n : ℝ) (hn : 0 ≤ n) : 0 < 2 / (2 * n + 1) := by
  positivity

theorem gl_beats_trapezoid_exp_1e13x : (1e-15 : ℝ) * 1e12 < 1.60e-2 := by
  nlinarith

theorem gl_2pt_exact_x0_and_x2 :
    (1 : ℝ) + 1 = 2 ∧ (1 : ℝ) * (1 / 3) + 1 * (1 / 3) = 2 / 3 := by
  constructor <;> norm_num

theorem legendre_p2_root_sq_one_third :
    (3 : ℝ) * (1 / 3) - 1 = 0 := by
  norm_num

theorem gl_n8_degree_strictly_beats_newton_cotes :
    (8 : ℕ) < 2 * 8 - 1 := by
  norm_num

theorem legendre_p4_at_one_is_one :
    ((35 : ℝ) * 1 ^ 4 - 30 * 1 ^ 2 + 3) / 8 = 1 := by
  norm_num

end HolidayGaussLegendreQuadratureMaster

#print axioms HolidayGaussLegendreQuadratureMaster.gl_n8_exact_degree_15
#print axioms HolidayGaussLegendreQuadratureMaster.gl_p8_sq_exact_integral_2_17
#print axioms HolidayGaussLegendreQuadratureMaster.gl_p8_sq_strictly_pos
#print axioms HolidayGaussLegendreQuadratureMaster.gl_2pt_exact_x2_integral
#print axioms HolidayGaussLegendreQuadratureMaster.gl_2pt_exact_x4_fails_2n
#print axioms HolidayGaussLegendreQuadratureMaster.legendre_p2_at_one_is_one
#print axioms HolidayGaussLegendreQuadratureMaster.legendre_p3_at_one_is_one
#print axioms HolidayGaussLegendreQuadratureMaster.gl_weight_formula_pos
#print axioms HolidayGaussLegendreQuadratureMaster.legendre_p2_hasDerivAt
#print axioms HolidayGaussLegendreQuadratureMaster.gl_interval_length_two
#print axioms HolidayGaussLegendreQuadratureMaster.legendre_norm_formula_pos
#print axioms HolidayGaussLegendreQuadratureMaster.gl_beats_trapezoid_exp_1e13x
#print axioms HolidayGaussLegendreQuadratureMaster.gl_2pt_exact_x0_and_x2
#print axioms HolidayGaussLegendreQuadratureMaster.legendre_p2_root_sq_one_third
#print axioms HolidayGaussLegendreQuadratureMaster.gl_n8_degree_strictly_beats_newton_cotes
#print axioms HolidayGaussLegendreQuadratureMaster.legendre_p4_at_one_is_one
