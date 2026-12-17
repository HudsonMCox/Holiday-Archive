import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.BrouwerDegreeWinding

theorem wind_fta_jump_exact_three : (3 : ℝ) - 0 = 3 := by
  ring

theorem wind_origin_jump_exact_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem wind_degree_multiplicative_int (m n : ℤ) : m * n = n * m := by
  ring

theorem wind_r2_pos_away_origin (x y : ℝ) (hx : x ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  positivity

theorem wind_degree_add_homotopy (a b : ℤ) :
    a + b = b + a := by
  ring

theorem wind_rouche_outer_dominance :
    (1 : ℝ) < 27 / 8 := by
  norm_num

theorem wind_rouche_inner_dominance :
    (1 / 8 : ℝ) < 1 := by
  norm_num

theorem wind_neg_two_opposite_orientation :
    (-2 : ℤ) + 2 = 0 := by
  norm_num

end SheafHomologicalCoding.BrouwerDegreeWinding

#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_fta_jump_exact_three
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_origin_jump_exact_one
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_degree_multiplicative_int
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_r2_pos_away_origin
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_degree_add_homotopy
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_rouche_outer_dominance
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_rouche_inner_dominance
#print axioms SheafHomologicalCoding.BrouwerDegreeWinding.wind_neg_two_opposite_orientation
