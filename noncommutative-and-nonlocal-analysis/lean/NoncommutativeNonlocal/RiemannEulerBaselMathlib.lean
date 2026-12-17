import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.RiemannEulerBasel

theorem eta2_half_zeta2_factor : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  ring

theorem eta4_seven_eighths_zeta4_factor : (1 : ℝ) - 1 / 8 = 7 / 8 := by
  ring

theorem euler_factor_p2_s2_exact : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by
  ring

theorem euler_factor_p3_s2_exact : (1 : ℝ) / (1 - 1 / 9) = 9 / 8 := by
  ring

theorem euler_two_prime_prod_p2_p3_s2 : ((4 : ℝ) / 3) * (9 / 8) = 3 / 2 := by
  ring

theorem harmonic_h4_exceeds_two : (2 : ℝ) < 1 + 1 / 2 + 1 / 3 + 1 / 4 := by
  norm_num

theorem harmonic_dyadic_block_ge_half : (1 / 2 : ℝ) ≤ 1 / 3 + 1 / 4 := by
  nlinarith

theorem riemann_euler_factor_gt_one (p : ℝ) (hp : 1 < p) :
    1 < 1 / (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hinv_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hden_pos : 0 < 1 - 1 / p := by linarith
  rw [one_lt_div hden_pos]
  have hinv_pos : 0 < 1 / p := by positivity
  linarith

theorem riemann_eta_ratio_s2_pos :
    (0 : ℝ) < 1 - 1 / 2 := by
  norm_num

end NoncommutativeNonlocal.RiemannEulerBasel

#print axioms NoncommutativeNonlocal.RiemannEulerBasel.eta2_half_zeta2_factor
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.eta4_seven_eighths_zeta4_factor
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.euler_factor_p2_s2_exact
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.euler_factor_p3_s2_exact
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.euler_two_prime_prod_p2_p3_s2
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.harmonic_h4_exceeds_two
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.harmonic_dyadic_block_ge_half
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.riemann_euler_factor_gt_one
#print axioms NoncommutativeNonlocal.RiemannEulerBasel.riemann_eta_ratio_s2_pos
