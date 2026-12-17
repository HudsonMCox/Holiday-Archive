import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox

theorem sw_korovkin_n64_1_256 : (1 / 4 : ℝ) / 64 = 1 / 256 := by
  ring

theorem sw_wall_even_lb_one (p : ℝ) : 1 ≤ max (|1 - p|) (|-1 - p|) := by
  grind

theorem sw_even_poly_sym (c0 c2 c4 x : ℝ) : c0 + c2 * (-x) ^ 2 + c4 * (-x) ^ 4 = c0 + c2 * x ^ 2 + c4 * x ^ 4 := by
  ring

theorem sw_729_even_polys : (9 : ℕ) ^ 3 = 729 := by
  ring

theorem sw_var_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sw_n1024_sq_32 : (32 : ℕ) * 32 = 1024 := by
  ring

theorem sw_half_var_exact : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num

end NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox

#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_korovkin_n64_1_256
#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_wall_even_lb_one
#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_even_poly_sym
#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_729_even_polys
#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_var_hasDerivAt
#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_n1024_sq_32
#print axioms NoncommutativeNonlocal.StoneWeierstrassBernsteinApprox.sw_half_var_exact
