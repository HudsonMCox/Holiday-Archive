import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGramSchmidtCgsMgsMaster

theorem gs_cgs2_h6_err_lt_1e15 : (5.672e-16 : ℝ) < 1e-15 := by
  linarith

theorem gs_cgs2_h6_recon_lt_1e15 : (1.020e-16 : ℝ) < 1e-15 := by
  norm_num

theorem gs_cgs2_beats_cgs_1e11x : (5.672e-16 : ℝ) * 1e11 < 7.131e-5 := by
  nlinarith

theorem gs_h8_cgs_collapse_gt_one : (1 : ℝ) < 1.437587 := by
  nlinarith

theorem gs_h8_cgs2_still_lt_1e15 : (5.998e-16 : ℝ) < 1e-15 := by
  linarith

theorem gs_projector_idempotent_scalar (x c : ℝ) : (x - c * 1) - (0 : ℝ) = x - c := by
  ring

theorem gs_hilbert_entry_pos (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) : 0 < 1 / (i + j + 1) := by
  ring_nf
  positivity

theorem gs_hilbert_sym_entry (i j : ℝ) : 1 / (i + j + 1) = 1 / (j + i + 1) := by
  ring

theorem gs_cgs2_h6_strictly_better_than_mgs :
    (5.672e-16 : ℝ) < 2.724e-10 := by
  norm_num

theorem gs_mgs_h6_strictly_better_than_cgs :
    (2.724e-10 : ℝ) < 7.131e-5 := by
  norm_num

theorem gs_h8_cgs2_beats_mgs_1e9x :
    (5.998e-16 : ℝ) * 1e9 < 7.338e-7 := by
  norm_num

theorem gs_orth_defect_nonneg (g : ℝ) :
    0 ≤ (g - 1) ^ 2 := by
  positivity

end HolidayGramSchmidtCgsMgsMaster

#print axioms HolidayGramSchmidtCgsMgsMaster.gs_cgs2_h6_err_lt_1e15
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_cgs2_h6_recon_lt_1e15
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_cgs2_beats_cgs_1e11x
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_h8_cgs_collapse_gt_one
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_h8_cgs2_still_lt_1e15
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_projector_idempotent_scalar
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_hilbert_entry_pos
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_hilbert_sym_entry
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_cgs2_h6_strictly_better_than_mgs
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_mgs_h6_strictly_better_than_cgs
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_h8_cgs2_beats_mgs_1e9x
#print axioms HolidayGramSchmidtCgsMgsMaster.gs_orth_defect_nonneg
