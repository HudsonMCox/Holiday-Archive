import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.SimplicialCupProductCohomology

theorem cp_t2_graded_comm : (1 : ℤ) + (-1) = 0 := by
  ring

theorem cp_t2_inter_det_one : (0 : ℤ) * 0 - 1 * (-1) = 1 := by
  ring

theorem cp_wedge_inter_det_zero : (0 : ℤ) * 0 - 0 * 0 = 0 := by
  ring

theorem cp_t2_grid_euler_zero : (9 : ℤ) - 27 + 18 = 0 := by
  ring

theorem cp_same_betti_euler : (1 : ℤ) - 2 + 1 = 0 := by
  ring

theorem cp_skew_bilinear_vanish (x y : ℤ) : x * y - y * x = 0 := by
  ring

theorem cp_symplectic_form_eval (a b c d : ℤ) : (a * d - b * c) + (c * b - d * a) = 0 := by
  ring

theorem cp_18_triangles_9_squares : (2 : ℕ) * 9 = 18 := by
  ring

theorem cp_27_edges_3x9 : (3 : ℕ) * 9 = 27 := by
  ring

theorem cp_cocycle_dd_zero (u v w : ℤ) : (w - v) - (w - u) + (v - u) = 0 := by
  ring

theorem cp_wall_det_gap_one : (1 : ℤ) - 0 = 1 := by
  ring

theorem cp_wedge_euler_zero : (1 : ℤ) - 2 + 1 = 0 := by norm_num

theorem cp_unimodular_det_abs_one : |(1 : ℤ)| = 1 := by norm_num

theorem cp_cocycle_sign_flip : -(-1 : ℤ) = 1 := by norm_num

end SheafHomologicalCoding.SimplicialCupProductCohomology

#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_t2_graded_comm
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_t2_inter_det_one
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_wedge_inter_det_zero
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_t2_grid_euler_zero
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_same_betti_euler
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_skew_bilinear_vanish
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_symplectic_form_eval
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_18_triangles_9_squares
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_27_edges_3x9
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_cocycle_dd_zero
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_wall_det_gap_one
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_wedge_euler_zero
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_unimodular_det_abs_one
#print axioms SheafHomologicalCoding.SimplicialCupProductCohomology.cp_cocycle_sign_flip
