import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.RieszRepresentationHilbertProj

theorem rr_leg_norms_exact : (2 : ℝ) / 1 = 2 ∧ (2 : ℝ) / 3 + 2 / 5 = 16 / 15 := by
  simp_all; ring

theorem rr_tent_l2_n1000_1_1500 : (2 : ℝ) / (3 * 1000) = 1 / 1500 := by
  ring

theorem rr_wall_dirac_ratio_sq_1500 : (3 : ℝ) * 1000 / 2 = 1500 := by
  ring

theorem rr_pyth_norm_split (p r : ℝ) : (p + r) ^ 2 = p ^ 2 + 2 * p * r + r ^ 2 := by
  ring

theorem rr_leg2_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (3 * t ^ 2 - 1)) (3 * x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ca_sphere_cyl_ratio_2_3 : ((4 / 3 : ℝ) * 27) / (2 * 27) = 2 / 3 := by
  ring

theorem rr_riesz_norm_sq_pos : (0 : ℝ) < 2 / 5 := by norm_num

theorem rr_leg2_at_one : (1 / 2 : ℝ) * (3 * 1 ^ 2 - 1) = 1 := by norm_num

end NoncommutativeNonlocal.RieszRepresentationHilbertProj

#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_leg_norms_exact
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_tent_l2_n1000_1_1500
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_wall_dirac_ratio_sq_1500
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_pyth_norm_split
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_leg2_hasDerivAt
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.ca_sphere_cyl_ratio_2_3
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_riesz_norm_sq_pos
#print axioms NoncommutativeNonlocal.RieszRepresentationHilbertProj.rr_leg2_at_one
