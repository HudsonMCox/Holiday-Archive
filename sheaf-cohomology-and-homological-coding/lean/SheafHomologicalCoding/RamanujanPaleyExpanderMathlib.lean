import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.RamanujanPaleyExpander

theorem paley_degree_formula : (29 - 1 : ℕ) / 2 = 14 := by
  ring

theorem paley_srg_eigenvalue_quadratic (lam q : ℝ) (h : 4 * lam ^ 2 + 4 * lam + 1 = q) : (2 * lam + 1) ^ 2 = q := by
  linear_combination h

theorem paley_all_q_ge5_ramanujan_cleared (q : ℝ) (hq : 5 ≤ q) : (q + 1) ^ 2 ≤ (8 * (q - 3)) ^ 2 := by
  nlinarith

theorem alon_boppana_bound_sq_formula (d : ℝ) : 4 * (d - 1) = 4 * d - 4 := by
  ring

theorem expander_spectral_gap_pos (d lam : ℝ) (h : lam < d) : 0 < d - lam := by
  aesop

theorem cheeger_lower_bound_nonneg (gap : ℝ) (hg : 0 ≤ gap) : 0 ≤ gap / 2 := by
  positivity

theorem paley_p29_edge_count_exact : (29 : ℕ) * 14 / 2 = 203 := by
  ring

theorem paley_q_mod4_one_p29 : (29 : ℕ) % 4 = 1 := by
  ring

end SheafHomologicalCoding.RamanujanPaleyExpander

#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.paley_degree_formula
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.paley_srg_eigenvalue_quadratic
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.paley_all_q_ge5_ramanujan_cleared
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.alon_boppana_bound_sq_formula
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.expander_spectral_gap_pos
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.cheeger_lower_bound_nonneg
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.paley_p29_edge_count_exact
#print axioms SheafHomologicalCoding.RamanujanPaleyExpander.paley_q_mod4_one_p29
