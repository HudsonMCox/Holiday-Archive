import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHadamardFischerDetBoundMaster

theorem hf_h4_det_sq_256 : (16 : ℤ) ^ 2 = 4 ^ 4 := by
  ring

theorem hf_h4_slack_zero : (4 : ℤ) ^ 4 - 16 ^ 2 = 0 := by
  ring

theorem hf_spd_block_det_15 : (4 : ℤ) * 4 - (-1) * (-1) = 15 := by
  ring

theorem hf_spd_fischer_gap_16 : (15 : ℤ) * 15 - 209 = 16 := by
  ring

theorem hf_spd_fischer_strict : (209 : ℤ) < 15 * 15 := by
  aesop

theorem hf_wall_indef_block_prod_1 : (-1 : ℤ) * (-1) = 1 := by
  ring

theorem hf_wall_indef_fischer_viol_24 : (25 : ℤ) - 1 = 24 := by
  ring

theorem hf_wall_indef_exceeds_prod : (1 : ℤ) < 25 := by
  aesop

theorem hf_wall_indef_hadamard_625 : (25 : ℤ) ^ 2 = 5 ^ 4 := by
  ring

theorem hf_2x2_hadamard_identity (a b c d : ℤ) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * d - b * c) ^ 2 = (a * c + b * d) ^ 2 := by
  ring

theorem hf_2x2_fischer_spd (a d c : ℤ) : a * d - c ^ 2 ≤ a * d := by
  nlinarith [sq_nonneg (c)]

theorem hf_spd_hadamard_bound : (209 : ℤ) ^ 2 < 17 * 18 * 18 * 17 := by
  aesop

theorem hf_spd_row_norm_prod : (17 : ℤ) * 18 * 18 * 17 = 93636 := by norm_num

theorem hf_spd_det_sq : (209 : ℤ) ^ 2 = 43681 := by norm_num

theorem hf_indef_hadamard_slack_zero : (5 : ℤ) ^ 4 - 25 ^ 2 = 0 := by norm_num

theorem hf_fischer_gap_pos : (0 : ℤ) < 16 := by norm_num

end HolidayHadamardFischerDetBoundMaster

#print axioms HolidayHadamardFischerDetBoundMaster.hf_h4_det_sq_256
#print axioms HolidayHadamardFischerDetBoundMaster.hf_h4_slack_zero
#print axioms HolidayHadamardFischerDetBoundMaster.hf_spd_block_det_15
#print axioms HolidayHadamardFischerDetBoundMaster.hf_spd_fischer_gap_16
#print axioms HolidayHadamardFischerDetBoundMaster.hf_spd_fischer_strict
#print axioms HolidayHadamardFischerDetBoundMaster.hf_wall_indef_block_prod_1
#print axioms HolidayHadamardFischerDetBoundMaster.hf_wall_indef_fischer_viol_24
#print axioms HolidayHadamardFischerDetBoundMaster.hf_wall_indef_exceeds_prod
#print axioms HolidayHadamardFischerDetBoundMaster.hf_wall_indef_hadamard_625
#print axioms HolidayHadamardFischerDetBoundMaster.hf_2x2_hadamard_identity
#print axioms HolidayHadamardFischerDetBoundMaster.hf_2x2_fischer_spd
#print axioms HolidayHadamardFischerDetBoundMaster.hf_spd_hadamard_bound
#print axioms HolidayHadamardFischerDetBoundMaster.hf_spd_row_norm_prod
#print axioms HolidayHadamardFischerDetBoundMaster.hf_spd_det_sq
#print axioms HolidayHadamardFischerDetBoundMaster.hf_indef_hadamard_slack_zero
#print axioms HolidayHadamardFischerDetBoundMaster.hf_fischer_gap_pos
