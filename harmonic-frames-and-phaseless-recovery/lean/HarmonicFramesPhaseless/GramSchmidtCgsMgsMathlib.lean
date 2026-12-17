import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.GramSchmidtCgsMgs

theorem gs_projector_idempotent_scalar (x c : ℝ) : (x - c * 1) - (0 : ℝ) = x - c := by
  ring

theorem gs_hilbert_entry_pos (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) : 0 < 1 / (i + j + 1) := by
  ring_nf
  positivity

theorem gs_hilbert_sym_entry (i j : ℝ) : 1 / (i + j + 1) = 1 / (j + i + 1) := by
  ring

theorem gs_orth_defect_nonneg (g : ℝ) :
    0 ≤ (g - 1) ^ 2 := by
  positivity

end HarmonicFramesPhaseless.GramSchmidtCgsMgs

#print axioms HarmonicFramesPhaseless.GramSchmidtCgsMgs.gs_projector_idempotent_scalar
#print axioms HarmonicFramesPhaseless.GramSchmidtCgsMgs.gs_hilbert_entry_pos
#print axioms HarmonicFramesPhaseless.GramSchmidtCgsMgs.gs_hilbert_sym_entry
#print axioms HarmonicFramesPhaseless.GramSchmidtCgsMgs.gs_orth_defect_nonneg
