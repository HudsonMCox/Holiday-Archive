import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.FrobeniusSchurCharacter

theorem fs_s3_burnside_six : (1 : ℝ) ^ 2 + 1 ^ 2 + 2 ^ 2 = 6 := by
  ring

theorem fs_g8_burnside_eight : (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 8 := by
  ring

theorem fs_s3_orth_triv_std : (1 : ℝ) * 1 * 2 + 3 * 1 * 0 + 2 * 1 * (-1) = 0 := by
  ring

theorem fs_s3_norm_std_six : (1 : ℝ) * 2 ^ 2 + 3 * 0 ^ 2 + 2 * (-1) ^ 2 = 6 := by
  ring

theorem fs_g8_norm_chi4_eight : (1 : ℝ) * 2 ^ 2 + 1 * (-2) ^ 2 = 8 := by
  ring

theorem fs_q8_nu2_neg_one : ((2 : ℝ) * 2 + 6 * (-2)) / 8 = -1 := by
  ring

theorem fs_d4_nu2_pos_one : ((6 : ℝ) * 2 + 2 * (-2)) / 8 = 1 := by
  ring

theorem fs_wall_q8_d4_gap_two : (1 : ℝ) - (-1) = 2 := by
  ring

theorem fs_wall_regular_norm_eight : (8 : ℝ) ^ 2 / 8 = 8 := by
  ring

theorem fs_wall_regular_excess_seven : (8 : ℝ) - 1 = 7 := by
  ring

theorem fs_burnside_hasDerivAt (d : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fs_class_sizes_sum_eight : (1 : ℝ) + 1 + 2 + 2 + 2 = 8 := by
  ring

theorem fs_s3_class_sum_six : (1 : ℝ) + 3 + 2 = 6 := by
  norm_num

theorem fs_s3_orth_triv_sign : (1 : ℝ) * 1 * 1 + 3 * 1 * (-1) + 2 * 1 * 1 = 0 := by
  norm_num

theorem fs_q8_nu2_sum_neg_eight : (2 : ℝ) * 2 + 6 * (-2) = -8 := by
  norm_num

theorem fs_d4_nu2_sum_pos_eight : (6 : ℝ) * 2 + 2 * (-2) = 8 := by
  norm_num

end NoncommutativeNonlocal.FrobeniusSchurCharacter

#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_s3_burnside_six
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_g8_burnside_eight
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_s3_orth_triv_std
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_s3_norm_std_six
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_g8_norm_chi4_eight
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_q8_nu2_neg_one
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_d4_nu2_pos_one
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_wall_q8_d4_gap_two
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_wall_regular_norm_eight
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_wall_regular_excess_seven
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_burnside_hasDerivAt
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_class_sizes_sum_eight
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_s3_class_sum_six
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_s3_orth_triv_sign
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_q8_nu2_sum_neg_eight
#print axioms NoncommutativeNonlocal.FrobeniusSchurCharacter.fs_d4_nu2_sum_pos_eight
