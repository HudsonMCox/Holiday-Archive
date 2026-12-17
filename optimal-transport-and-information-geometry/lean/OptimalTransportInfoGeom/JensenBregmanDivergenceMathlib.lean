import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.JensenBregmanDivergence

theorem jb_three_point_algebraic_identity (fp fq fr gp gq gr p q r : ℝ) : (fp - fq - (p - q) * gq) = (fp - fr - (p - r) * gr) + (fr - fq - (r - q) * gq) + (p - r) * (gr - gq) := by
  ring

theorem jb_quadratic_bregman_exact_sq (x y : ℝ) : x ^ 2 - y ^ 2 - (x - y) * (2 * y) = (x - y) ^ 2 := by
  ring

theorem jb_quadratic_bregman_nonneg (x y : ℝ) : 0 ≤ x ^ 2 - y ^ 2 - (x - y) * (2 * y) := by
  nlinarith [sq_nonneg (x + (-1 : ℝ) * (y))]

theorem jb_quadratic_gen_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem jb_bregman_self_zero (f g x : ℝ) :
    f - f - (x - x) * g = 0 := by
  ring

end OptimalTransportInfoGeom.JensenBregmanDivergence

#print axioms OptimalTransportInfoGeom.JensenBregmanDivergence.jb_three_point_algebraic_identity
#print axioms OptimalTransportInfoGeom.JensenBregmanDivergence.jb_quadratic_bregman_exact_sq
#print axioms OptimalTransportInfoGeom.JensenBregmanDivergence.jb_quadratic_bregman_nonneg
#print axioms OptimalTransportInfoGeom.JensenBregmanDivergence.jb_quadratic_gen_hasDerivAt
#print axioms OptimalTransportInfoGeom.JensenBregmanDivergence.jb_bregman_self_zero
