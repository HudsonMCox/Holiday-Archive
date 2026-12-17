import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.ArikanPolarCoding

theorem arikan_bec_martingale_conservation (z : ℝ) : ((2 * z - z ^ 2) + z ^ 2) / 2 = z := by
  ring

theorem arikan_bec_capacity_conservation (z : ℝ) : (1 - (2 * z - z ^ 2)) + (1 - z ^ 2) = 2 * (1 - z) := by
  ring

theorem arikan_polarization_variance_split (z : ℝ) : (2 * z - z ^ 2) - z ^ 2 = 2 * z * (1 - z) := by
  ring

theorem arikan_good_channel_improves (z : ℝ) (h0 : 0 < z) (h1 : z < 1) : z ^ 2 < z := by
  nlinarith

theorem arikan_bad_channel_degrades (z : ℝ) (h0 : 0 < z) (h1 : z < 1) : z < 2 * z - z ^ 2 := by
  nlinarith

theorem arikan_unit_interval_preserved (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ z ^ 2 ∧ 2 * z - z ^ 2 ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem arikan_n1024_blocklength_pow2 : (2 : ℕ) ^ 10 = 1024 := by
  ring

theorem arikan_split_step_symmetry (z : ℝ) : (2 * z - z ^ 2) - z = z - z ^ 2 := by
  ring

theorem arikan_variance_step_nonneg (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ z * (1 - z) := by
  positivity

theorem arikan_two_step_martingale_exact (z : ℝ) :
    let zm := 2 * z - z ^ 2
    let zp := z ^ 2
    ((2 * zm - zm ^ 2) + zm ^ 2 + (2 * zp - zp ^ 2) + zp ^ 2) / 4 = z := by
  ring

theorem arikan_variance_strictly_pos_interior (z : ℝ) (h0 : 0 < z) (h1 : z < 1) :
    0 < 2 * z * (1 - z) := by
  nlinarith

theorem arikan_polar_fixed_points_zero_one (z : ℝ) (h : z * (1 - z) = 0) :
    z = 0 ∨ z = 1 := by
  rcases mul_eq_zero.mp h with hz | h1
  · exact Or.inl hz
  · exact Or.inr (by linarith)

theorem arikan_good_channel_contraction_ratio (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    z ^ 2 ≤ z / 2 := by
  nlinarith

end SheafHomologicalCoding.ArikanPolarCoding

#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_bec_martingale_conservation
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_bec_capacity_conservation
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_polarization_variance_split
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_good_channel_improves
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_bad_channel_degrades
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_unit_interval_preserved
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_n1024_blocklength_pow2
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_split_step_symmetry
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_variance_step_nonneg
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_two_step_martingale_exact
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_variance_strictly_pos_interior
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_polar_fixed_points_zero_one
#print axioms SheafHomologicalCoding.ArikanPolarCoding.arikan_good_channel_contraction_ratio
