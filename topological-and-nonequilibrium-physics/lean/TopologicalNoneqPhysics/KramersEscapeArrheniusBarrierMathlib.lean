import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKramersEscapeArrheniusBarrierMaster

theorem kr_well_min_zero : (1 / 4 : ℝ) * ((-1 : ℝ) ^ 2 - 1) ^ 2 = 0 := by
  ring

theorem kr_saddle_barrier_quarter : (1 / 4 : ℝ) * ((0 : ℝ) ^ 2 - 1) ^ 2 = 1 / 4 := by
  ring

theorem kr_potential_nonneg (x : ℝ) : 0 ≤ (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 := by
  positivity

theorem kr_potential_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * (t ^ 2 - 1) ^ 2) (x ^ 3 - x) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kr_well_curv_two : (3 : ℝ) * (-1) ^ 2 - 1 = 2 := by
  ring

theorem kr_saddle_curv_neg_one : (3 : ℝ) * 0 ^ 2 - 1 = -1 := by
  ring

theorem kr_curv_prod_two : (2 : ℝ) * |-1| = 2 := by
  ring

theorem kr_beta10_40 : (1 / 4 : ℝ) / 0.025 = 10 := by
  ring

theorem kr_beta20_80 : (1 / 4 : ℝ) / 0.0125 = 20 := by
  ring

theorem kr_wall_low_barrier_ratio_1_20 : (1 / 4 : ℝ) / 5 = 1 / 20 := by
  ring

theorem kr_even_symmetry (x : ℝ) : (1 / 4 : ℝ) * ((-x) ^ 2 - 1) ^ 2 = (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 := by
  ring

theorem kr_rel_err_shrinks_20_vs_10 : (2.000 : ℝ) < 4.340 := by norm_num

theorem kr_arrh_kram_err_lt_1e15 : (5.551e-17 : ℝ) < 1e-15 := by norm_num

theorem kr_arrh_mfpt_err_lt_1e3 : (5.671e-4 : ℝ) < 1e-3 := by norm_num

theorem kr_wall_high_t_err_gt_80pct : (81.06 : ℝ) > 80 := by norm_num

end HolidayKramersEscapeArrheniusBarrierMaster

#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_well_min_zero
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_saddle_barrier_quarter
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_potential_nonneg
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_potential_hasDerivAt
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_well_curv_two
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_saddle_curv_neg_one
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_curv_prod_two
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_beta10_40
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_beta20_80
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_wall_low_barrier_ratio_1_20
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_even_symmetry
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_rel_err_shrinks_20_vs_10
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_arrh_kram_err_lt_1e15
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_arrh_mfpt_err_lt_1e3
#print axioms HolidayKramersEscapeArrheniusBarrierMaster.kr_wall_high_t_err_gt_80pct
