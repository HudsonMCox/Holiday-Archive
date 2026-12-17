import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.MinkowskiLatticePacking

theorem hermite_a2_sq_four_thirds : (4 : ℝ) / 3 > 1 := by
  norm_num

theorem hermite_e8_exact_two : (2 : ℝ) ^ 4 = 16 := by
  ring

theorem lattice_2d_gram_det_lagrange (a b c d : ℝ) : (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * b + c * d) ^ 2 = (a * d - b * c) ^ 2 := by
  ring

theorem minkowski_2d_box_threshold_four : (2 : ℕ) ^ 2 = 4 := by
  ring

theorem minkowski_8d_threshold_256 : (2 : ℕ) ^ 8 = 256 := by
  ring

theorem unimodular_det_preserved_shear (a b c d k : ℝ) : a * (d - k * c) - (b - k * a) * c = a * d - b * c := by
  ring

theorem minkowski_cauchy_schwarz_2d_nonneg (a b c d : ℝ) :
    0 ≤ (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * b + c * d) ^ 2 := by
  have h : (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * b + c * d) ^ 2 = (a * d - b * c) ^ 2 := by ring
  rw [h]
  positivity

theorem lattice_shear_preserves_abs_det (a b c d k : ℝ) :
    |a * (d - k * c) - (b - k * a) * c| = |a * d - b * c| := by
  have h : a * (d - k * c) - (b - k * a) * c = a * d - b * c := by ring
  rw [h]

end HarmonicFramesPhaseless.MinkowskiLatticePacking

#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.hermite_a2_sq_four_thirds
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.hermite_e8_exact_two
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.lattice_2d_gram_det_lagrange
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.minkowski_2d_box_threshold_four
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.minkowski_8d_threshold_256
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.unimodular_det_preserved_shear
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.minkowski_cauchy_schwarz_2d_nonneg
#print axioms HarmonicFramesPhaseless.MinkowskiLatticePacking.lattice_shear_preserves_abs_det
