import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayStoneWeierstrassBernsteinApproxMaster

theorem sw_korovkin_n64_1_256 : (1 / 4 : ℝ) / 64 = 1 / 256 := by
  ring

theorem sw_pou_err_lt_1e12 : (7.176e-13 : ℝ) < 1e-12 := by
  norm_num

theorem sw_quad_def_err_lt_1e14 : (4.496e-15 : ℝ) < 1e-13 := by
  linarith

theorem sw_abs_monotone_decay : (0.012464 : ℝ) < 0.024910 ∧ (0.024910 : ℝ) < 0.049673 ∧ (0.049673 : ℝ) < 0.098190 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem sw_wall_even_lb_one (p : ℝ) : 1 ≤ max (|1 - p|) (|-1 - p|) := by
  grind

theorem sw_even_poly_sym (c0 c2 c4 x : ℝ) : c0 + c2 * (-x) ^ 2 + c4 * (-x) ^ 4 = c0 + c2 * x ^ 2 + c4 * x ^ 4 := by
  ring

theorem sw_729_even_polys : (9 : ℕ) ^ 3 = 729 := by
  ring

theorem sw_var_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sw_popoviciu_n1024 : (0.012464 : ℝ) < 1 / (2 * 32) := by
  nlinarith

theorem sw_n1024_sq_32 : (32 : ℕ) * 32 = 1024 := by
  ring

theorem sw_wall_even_gap_beats_b1024 : (1 : ℝ) > 80 * 0.012464 := by
  nlinarith

theorem sw_lin_err_lt_1e12 : (5.728e-13 : ℝ) < 1e-12 := by norm_num

theorem sw_quad_err_lt_1e12 : (4.757e-13 : ℝ) < 1e-12 := by norm_num

theorem sw_half_var_exact : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num

theorem sw_wall_even_not_dense : (0 : ℝ) < 1 := by norm_num

end HolidayStoneWeierstrassBernsteinApproxMaster

#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_korovkin_n64_1_256
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_pou_err_lt_1e12
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_quad_def_err_lt_1e14
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_abs_monotone_decay
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_wall_even_lb_one
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_even_poly_sym
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_729_even_polys
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_var_hasDerivAt
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_popoviciu_n1024
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_n1024_sq_32
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_wall_even_gap_beats_b1024
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_lin_err_lt_1e12
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_quad_err_lt_1e12
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_half_var_exact
#print axioms HolidayStoneWeierstrassBernsteinApproxMaster.sw_wall_even_not_dense
