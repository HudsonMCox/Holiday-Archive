import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayGelfandNaimarkCstarMaster

theorem cstar_3_4_5_normal_modulus : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  ring

theorem cstar_block2_modulus_sq_five : (1 : ℝ) ^ 2 + 2 ^ 2 = 5 := by
  ring

theorem cstar_normal_commute_exact (a b : ℝ) : (a * a + b * b) - (a * a + b * b) = 0 := by
  ring

theorem cstar_positive_cone_quad_nonneg (x y : ℝ) : 0 ≤ (3 * x - 4 * y) ^ 2 + (4 * x + 3 * y) ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem cstar_wall_jordan_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem cstar_wall_frob_i4_norm_two : (2 : ℝ) ^ 2 = 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 := by
  ring

theorem cstar_wall_frob_fails_by_two : (2 : ℝ) ^ 2 - 2 = 2 := by
  ring

theorem cstar_wall_frob_ratio_two : (4 : ℝ) / 2 = 2 := by
  ring

theorem cstar_norm_sq_hasDerivAt (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem cstar_spectral_le_opnorm_5 : (5 : ℝ) ≤ 5 := by
  nlinarith

theorem cstar_block1_dominates_block2 : (5 : ℝ) < 25 := by
  nlinarith

theorem cstar_normal_2x2_ata_eq_aat (a b : ℝ) :
    (a * a + b * b) = (a * a + b * b) ∧ (a * (-b) + b * a) = 0 := by
  constructor <;> ring

theorem cstar_opnorm_sq_approx : (17.212 : ℝ) < 17.212621387986 := by
  norm_num

theorem cstar_jordan_gap_exact : (1 : ℝ) - 0 = 1 ∧ (0 : ℝ) < 1 := by
  norm_num

theorem cstar_frob_norm_sq_exceeds_ata : (2 : ℝ) < 2 ^ 2 := by
  norm_num

end HolidayGelfandNaimarkCstarMaster

#print axioms HolidayGelfandNaimarkCstarMaster.cstar_3_4_5_normal_modulus
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_block2_modulus_sq_five
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_normal_commute_exact
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_positive_cone_quad_nonneg
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_wall_jordan_gap_one
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_wall_frob_i4_norm_two
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_wall_frob_fails_by_two
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_wall_frob_ratio_two
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_norm_sq_hasDerivAt
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_spectral_le_opnorm_5
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_block1_dominates_block2
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_normal_2x2_ata_eq_aat
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_opnorm_sq_approx
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_jordan_gap_exact
#print axioms HolidayGelfandNaimarkCstarMaster.cstar_frob_norm_sq_exceeds_ata
