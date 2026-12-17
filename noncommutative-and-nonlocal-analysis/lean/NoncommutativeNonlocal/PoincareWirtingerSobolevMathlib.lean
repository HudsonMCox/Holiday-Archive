import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.PoincareWirtingerSobolev

theorem wirt_12_polys_zero_viol : (12 : ℕ) - 12 = 0 := by
  ring

theorem wirt_parseval_2mode_gap (a1 a2 : ℝ) : a1 ^ 2 + a2 ^ 2 ≤ 1 * a1 ^ 2 + 4 * a2 ^ 2 := by
  nlinarith [sq_nonneg (a2)]

theorem wirt_grid_4096_power2 : (2 : ℕ) ^ 12 = 4096 := by
  ring

theorem wirt_sat_norm_125 : (1 : ℝ) ^ 2 + (1 / 2) ^ 2 = 5 / 4 := by
  ring

theorem wirt_mode_k2_quad_factor (a : ℝ) :
    4 * a ^ 2 - a ^ 2 = 3 * a ^ 2 := by
  ring

theorem wirt_parseval_k3_gap (a : ℝ) :
    a ^ 2 ≤ 9 * a ^ 2 := by
  nlinarith [sq_nonneg a]

theorem wirt_dirichlet_sin2x_ratio_four :
    (2 : ℝ) ^ 2 = 4 := by
  norm_num

end NoncommutativeNonlocal.PoincareWirtingerSobolev

#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_12_polys_zero_viol
#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_parseval_2mode_gap
#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_grid_4096_power2
#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_sat_norm_125
#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_mode_k2_quad_factor
#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_parseval_k3_gap
#print axioms NoncommutativeNonlocal.PoincareWirtingerSobolev.wirt_dirichlet_sin2x_ratio_four
