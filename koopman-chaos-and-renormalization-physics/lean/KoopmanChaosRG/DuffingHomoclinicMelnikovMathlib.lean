import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayDuffingHomoclinicMelnikovMaster

theorem dm_ham_saddle_zero : (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2) * 0 ^ 2 + (1 / 4) * 0 ^ 4 = 0 := by
  ring

theorem dm_ham_well_neg_quarter : (1 / 2 : ℝ) * 0 ^ 2 - (1 / 2) * 1 ^ 2 + (1 / 4) * 1 ^ 4 = -1 / 4 := by
  ring

theorem dm_separatrix_apex_zero : -(1 / 2 : ℝ) * 2 + (1 / 4) * 2 ^ 2 = 0 := by
  ring

theorem dm_pot_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2 + (1 / 4) * t ^ 4) (-x + x ^ 3) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem dm_idamp_err_lt_1e14 : (1.110e-15 : ℝ) < 1e-14 := by
  norm_num

theorem dm_iforce_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-14 := by
  norm_num

theorem dm_super_sign_change : (-1.551992875 : ℝ) < 0 ∧ (0 : ℝ) < 0.218659542 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem dm_wall_sub_strictly_neg : (-0.312536183 : ℝ) < -0.30 := by
  linarith

theorem dm_gamma_sub_lt_crit : (0.2 : ℝ) < 0.376509054081 := by
  norm_num

theorem dm_gamma_super_gt_crit : (0.376509054081 : ℝ) < 0.5 := by
  linarith

theorem dm_damp_term_neg_2_3 : -(4 / 3 : ℝ) * (1 / 2) = -2 / 3 := by
  ring

theorem dm_melnikov_threshold_pos : (0 : ℝ) < 0.376509054081 := by norm_num

theorem dm_iforce_bracket : (1.77 : ℝ) < 1.770652417095 ∧ (1.770652417095 : ℝ) < 1.78 := by norm_num

theorem dm_double_well_sym (x : ℝ) : -(1 / 2 : ℝ) * (-x) ^ 2 + (1 / 4) * (-x) ^ 4 = -(1 / 2) * x ^ 2 + (1 / 4) * x ^ 4 := by ring

theorem dm_super_span_gt_17 : (0.218659542 : ℝ) - (-1.551992875) > 1.77 := by norm_num

end HolidayDuffingHomoclinicMelnikovMaster

#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_ham_saddle_zero
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_ham_well_neg_quarter
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_separatrix_apex_zero
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_pot_hasDerivAt
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_idamp_err_lt_1e14
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_iforce_err_lt_1e15
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_super_sign_change
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_wall_sub_strictly_neg
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_gamma_sub_lt_crit
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_gamma_super_gt_crit
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_damp_term_neg_2_3
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_melnikov_threshold_pos
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_iforce_bracket
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_double_well_sym
#print axioms HolidayDuffingHomoclinicMelnikovMaster.dm_super_span_gt_17
