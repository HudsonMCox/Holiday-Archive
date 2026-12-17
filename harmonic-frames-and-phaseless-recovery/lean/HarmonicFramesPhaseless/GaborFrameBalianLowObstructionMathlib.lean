import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.GaborFrameBalianLowObstruction

theorem gb_oversampled_red_four : (64 : ℕ) / (4 * 4) = 4 := by
  ring

theorem gb_critical_red_one : (64 : ℕ) / (8 * 8) = 1 := by
  ring

theorem gb_over_atoms_256 : (16 : ℕ) * 16 = 256 := by
  ring

theorem gb_crit_atoms_64 : (8 : ℕ) * 8 = 64 := by
  ring

theorem gb_zak_midpoint_half : (8 : ℕ) / 2 = 4 := by
  ring

end HarmonicFramesPhaseless.GaborFrameBalianLowObstruction

#print axioms HarmonicFramesPhaseless.GaborFrameBalianLowObstruction.gb_oversampled_red_four
#print axioms HarmonicFramesPhaseless.GaborFrameBalianLowObstruction.gb_critical_red_one
#print axioms HarmonicFramesPhaseless.GaborFrameBalianLowObstruction.gb_over_atoms_256
#print axioms HarmonicFramesPhaseless.GaborFrameBalianLowObstruction.gb_crit_atoms_64
#print axioms HarmonicFramesPhaseless.GaborFrameBalianLowObstruction.gb_zak_midpoint_half
