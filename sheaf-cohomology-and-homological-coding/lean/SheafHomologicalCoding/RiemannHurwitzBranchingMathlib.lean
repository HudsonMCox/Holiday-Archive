import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.RiemannHurwitzBranching

theorem rh_hyperelliptic_formula (g : ℝ) : 2 * (-2) + (2 * g + 2) = 2 * g - 2 := by
  ring

theorem rh_fermat_identity (n : ℝ) : n * (-2) + n * (n - 1) = (n - 1) * (n - 2) - 2 := by
  ring

theorem rh_elliptic_etale_invariant (d : ℝ) : d * (2 * 1 - 2) + 0 = 2 * 1 - 2 := by
  ring

theorem rh_fermat_n4_genus_three : ((4 : ℝ) - 1) * (4 - 2) / 2 = 3 := by
  ring

theorem rh_fermat_n5_genus_six : ((5 : ℝ) - 1) * (5 - 2) / 2 = 6 := by
  ring

theorem rh_nodal_cubic_param (t : ℝ) : (t * (t ^ 2 - 1)) ^ 2 = (t ^ 2 - 1) ^ 2 * ((t ^ 2 - 1) + 1) := by
  ring

theorem rh_nodal_pa_minus_pg_one : ((3 : ℝ) - 1) * (3 - 2) / 2 - 0 = 1 := by
  ring

theorem rh_genus_curve_hasDerivAt (n : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (x - 1) * (x - 2)) (n - 3 / 2) n := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem rh_fermat_n3_elliptic : ((3 : ℝ) - 1) * (3 - 2) / 2 = 1 := by
  ring

theorem rh_hyperelliptic_g2_six_pts : (2 : ℝ) * 2 + 2 = 6 := by
  ring

theorem rh_genus_nonneg_ge2 (n : ℝ) (hn : 2 ≤ n) : 0 ≤ (n - 1) * (n - 2) := by
  nlinarith

theorem rh_euler_char_even (g : ℤ) : (2 * g - 2) % 2 = 0 := by
  omega

theorem rh_fermat_n6_genus_ten : ((6 : ℝ) - 1) * (6 - 2) / 2 = 10 := by
  norm_num

theorem rh_wall_odd_ram_not_even : (-3 : ℤ) % 2 ≠ 0 := by
  omega

theorem rh_nodal_delta_exact_one : (1 : ℝ) - 0 = 1 := by
  norm_num

end SheafHomologicalCoding.RiemannHurwitzBranching

#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_hyperelliptic_formula
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_fermat_identity
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_elliptic_etale_invariant
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_fermat_n4_genus_three
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_fermat_n5_genus_six
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_nodal_cubic_param
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_nodal_pa_minus_pg_one
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_genus_curve_hasDerivAt
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_fermat_n3_elliptic
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_hyperelliptic_g2_six_pts
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_genus_nonneg_ge2
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_euler_char_even
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_fermat_n6_genus_ten
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_wall_odd_ram_not_even
#print axioms SheafHomologicalCoding.RiemannHurwitzBranching.rh_nodal_delta_exact_one
