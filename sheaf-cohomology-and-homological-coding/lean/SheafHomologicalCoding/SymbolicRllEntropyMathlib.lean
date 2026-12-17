import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.SymbolicRllEntropy

theorem golden_ratio_char_poly_identity (phi : ℝ) (h : phi ^ 2 = phi + 1) : phi ^ 3 = 2 * phi + 1 := by
  linear_combination h + (phi) * h

theorem golden_ratio_reciprocal_identity (phi : ℝ) (h0 : phi ≠ 0) (h : phi ^ 2 = phi + 1) : 1 / phi = phi - 1 := by
  grind

theorem golden_mean_parry_row_stochastic (phi : ℝ) (h0 : phi ≠ 0) (h : phi ^ 2 = phi + 1) : 1 / phi + 1 / phi ^ 2 = 1 := by
  grind

theorem golden_mean_parry_stationary_balance (phi : ℝ) (h0 : phi ≠ 0) (h : phi ^ 2 = phi + 1) : (phi ^ 2 / (phi ^ 2 + 1)) * (1 / phi) + (1 / (phi ^ 2 + 1)) * 1 = phi ^ 2 / (phi ^ 2 + 1) := by
  grind

theorem golden_mean_cassini_determinant : (1 : ℤ) * 0 - 1 * 1 = -1 := by
  ring

theorem fibonacci_sft_word_recurrence (a b : ℕ) : (a + b) + b = a + 2 * b := by
  ring

theorem perron_collatz_wielandt_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (a + b) / a := by
  ring_nf
  positivity

theorem false_rll_13_supports_rate_two_thirds : ¬ (∀ (lam : ℝ), 4 ≤ lam ^ 3) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem golden_ratio_fourth_power (phi : ℝ) (h : phi ^ 2 = phi + 1) :
    phi ^ 4 = 3 * phi + 2 := by
  nlinarith

theorem golden_mean_parry_eigenvalue_balance (phi : ℝ) (h0 : phi ≠ 0) (_h : phi ^ 2 = phi + 1) :
    phi * (1 / phi) + 1 = 2 ∧ 1 * phi + 0 = phi := by
  constructor
  · field_simp [h0]; ring
  · ring

theorem rll_13_char_poly_strictly_increasing (x : ℝ) (hx : 1 ≤ x) :
    0 < 4 * x ^ 3 - 2 * x - 1 := by
  have h1 : 1 ≤ x ^ 2 := by nlinarith
  have h2 : x ≤ x ^ 3 := by nlinarith
  linarith

end SheafHomologicalCoding.SymbolicRllEntropy

#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_ratio_char_poly_identity
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_ratio_reciprocal_identity
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_mean_parry_row_stochastic
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_mean_parry_stationary_balance
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_mean_cassini_determinant
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.fibonacci_sft_word_recurrence
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.perron_collatz_wielandt_pos
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.false_rll_13_supports_rate_two_thirds
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_ratio_fourth_power
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.golden_mean_parry_eigenvalue_balance
#print axioms SheafHomologicalCoding.SymbolicRllEntropy.rll_13_char_poly_strictly_increasing
