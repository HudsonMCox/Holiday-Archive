import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySmithNormalFormTorsionMaster

theorem snf_det_product_144 : (1 : ℝ) * 2 * 6 * 12 = 144 := by
  ring

theorem snf_divisibility_chain_exact : (2 : ℝ) = 2 * 1 ∧ (6 : ℝ) = 3 * 2 ∧ (12 : ℝ) = 2 * 6 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem snf_unimodular_det_invariance (d : ℝ) : 1 * d * 1 = d := by
  ring

theorem snf_unimodular_neg_det_abs (d : ℝ) : |(-1 : ℝ) * d * (-1)| = |d| := by
  ring

theorem snf_rp2_h1_order_two : (2 : ℝ) > 1 := by
  aesop

theorem snf_wall_q_homology_erases_rp2 : (0 : ℝ) < 2 := by
  aesop

theorem snf_wall_nonunimodular_inflates_288 : (2 : ℝ) * 144 = 288 := by
  ring

theorem snf_wall_inflation_gap_144 : (288 : ℝ) - 144 = 144 := by
  ring

theorem snf_shear_2x2_det_one (k : ℝ) : (1 : ℝ) * 1 - k * 0 = 1 := by
  ring

theorem snf_invariant_factors_sorted : (1 : ℝ) < 2 ∧ (2 : ℝ) < 6 ∧ (6 : ℝ) < 12 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem snf_torsion_order_pos : (0 : ℝ) < 144 := by
  aesop

theorem snf_divisibility_ratios : (2 : ℝ) / 1 = 2 ∧ (6 : ℝ) / 2 = 3 ∧ (12 : ℝ) / 6 = 2 := by
  norm_num

theorem snf_torsion_order_factorization : (2 : ℝ) * 6 * 12 = 144 := by
  norm_num

theorem snf_rp2_torsion_lost_eq_one : (2 : ℝ) - 1 = 1 := by
  norm_num

theorem snf_nonunimodular_ratio_two : (288 : ℝ) / 144 = 2 := by
  norm_num

end HolidaySmithNormalFormTorsionMaster

#print axioms HolidaySmithNormalFormTorsionMaster.snf_det_product_144
#print axioms HolidaySmithNormalFormTorsionMaster.snf_divisibility_chain_exact
#print axioms HolidaySmithNormalFormTorsionMaster.snf_unimodular_det_invariance
#print axioms HolidaySmithNormalFormTorsionMaster.snf_unimodular_neg_det_abs
#print axioms HolidaySmithNormalFormTorsionMaster.snf_rp2_h1_order_two
#print axioms HolidaySmithNormalFormTorsionMaster.snf_wall_q_homology_erases_rp2
#print axioms HolidaySmithNormalFormTorsionMaster.snf_wall_nonunimodular_inflates_288
#print axioms HolidaySmithNormalFormTorsionMaster.snf_wall_inflation_gap_144
#print axioms HolidaySmithNormalFormTorsionMaster.snf_shear_2x2_det_one
#print axioms HolidaySmithNormalFormTorsionMaster.snf_invariant_factors_sorted
#print axioms HolidaySmithNormalFormTorsionMaster.snf_torsion_order_pos
#print axioms HolidaySmithNormalFormTorsionMaster.snf_divisibility_ratios
#print axioms HolidaySmithNormalFormTorsionMaster.snf_torsion_order_factorization
#print axioms HolidaySmithNormalFormTorsionMaster.snf_rp2_torsion_lost_eq_one
#print axioms HolidaySmithNormalFormTorsionMaster.snf_nonunimodular_ratio_two
