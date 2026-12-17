import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.SturmLiouvilleBessel

theorem sturm_orthogonality_distinct_eigenvalues (l1 l2 ip : ℝ) (hne : l1 ≠ l2) (h : (l1 - l2) * ip = 0) : ip = 0 := by
  grind

theorem bessel_lommel_norm_nonneg (j1 : ℝ) : 0 ≤ j1 ^ 2 / 2 := by
  positivity

theorem rayleigh_quotient_nonneg (num den : ℝ) (hn : 0 ≤ num) (hd : 0 < den) : 0 ≤ num / den := by
  positivity

theorem bessel_three_term_recurrence_scaled (x j0 j1 j2 : ℝ) (h : x * (j0 + j2) = 2 * j1) : x * j0 + x * j2 - 2 * j1 = 0 := by
  linear_combination h

theorem sturm_green_wronskian_antisym (u v du dv : ℝ) : (u * dv - v * du) + (v * du - u * dv) = 0 := by
  ring

theorem rayleigh_parabola_trial_boundary_zero : (1 : ℝ) - 1 ^ 2 = 0 := by
  ring

theorem bessel_parabola_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sturm_rayleigh_monotone_eigenvalue (lam1 r1 r2 : ℝ) (h1 : lam1 ≤ r1) (h2 : r1 ≤ r2) :
    lam1 ≤ r2 := by
  linarith

theorem bessel_parabola_rayleigh_exact :
    (1 : ℝ) / (1 / 6) = 6 := by
  norm_num

end NoncommutativeNonlocal.SturmLiouvilleBessel

#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.sturm_orthogonality_distinct_eigenvalues
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.bessel_lommel_norm_nonneg
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.rayleigh_quotient_nonneg
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.bessel_three_term_recurrence_scaled
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.sturm_green_wronskian_antisym
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.rayleigh_parabola_trial_boundary_zero
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.bessel_parabola_hasDerivAt
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.sturm_rayleigh_monotone_eigenvalue
#print axioms NoncommutativeNonlocal.SturmLiouvilleBessel.bessel_parabola_rayleigh_exact
