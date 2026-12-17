import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFloquetMathieuParametricResMaster

theorem fm_det_stab_err_lt_1e15 : (9.992e-16 : ℝ) < 1e-14 := by
  norm_num

theorem fm_det_res_err_lt_1e14 : (3.775e-15 : ℝ) < 1e-14 := by
  linarith

theorem fm_res_trace_outside_band : (-2.153935443535 : ℝ) < -2 := by
  norm_num

theorem fm_res_disc_pos : (-2.153935443535 : ℝ) ^ 2 - 4 > 0.6 := by
  nlinarith

theorem fm_floquet_exp_near_eps_4 : |(0.124100171 : ℝ) - 0.5 / 4| < 0.001 := by
  norm_num

theorem fm_sl2_charpoly_disc (t : ℝ) (h : t < -2) : 0 < t ^ 2 - 4 := by
  nlinarith

theorem fm_vieta_prod_one (m1 m2 : ℝ) (h : m1 * m2 = 1) (hm : m1 ≠ 0) : m2 = 1 / m1 := by
  field_simp; ring
  nlinarith

theorem fm_avg_disc_marginal : (-2 : ℝ) ^ 2 - 4 = 0 := by
  ring

theorem fm_period_ratio_1_to_2 : (2 : ℝ) / 1 = 2 := by
  ring

theorem fm_mult_prod_close_one : |(-1.476792025342 : ℝ) * (-0.677143418193) - 1| < 1e-11 := by
  nlinarith

theorem fm_mu1_abs_gt_one : (1 : ℝ) < |-1.476792025342| := by norm_num

theorem fm_mu2_abs_lt_one : |-0.677143418193| < (1 : ℝ) := by norm_num

theorem fm_floquet_exp_pos : (0 : ℝ) < 0.124100171 := by norm_num

theorem fm_wall_avg_amp_one : (1 : ℝ) < 35.825140 := by norm_num

end HolidayFloquetMathieuParametricResMaster

#print axioms HolidayFloquetMathieuParametricResMaster.fm_det_stab_err_lt_1e15
#print axioms HolidayFloquetMathieuParametricResMaster.fm_det_res_err_lt_1e14
#print axioms HolidayFloquetMathieuParametricResMaster.fm_res_trace_outside_band
#print axioms HolidayFloquetMathieuParametricResMaster.fm_res_disc_pos
#print axioms HolidayFloquetMathieuParametricResMaster.fm_floquet_exp_near_eps_4
#print axioms HolidayFloquetMathieuParametricResMaster.fm_sl2_charpoly_disc
#print axioms HolidayFloquetMathieuParametricResMaster.fm_vieta_prod_one
#print axioms HolidayFloquetMathieuParametricResMaster.fm_avg_disc_marginal
#print axioms HolidayFloquetMathieuParametricResMaster.fm_period_ratio_1_to_2
#print axioms HolidayFloquetMathieuParametricResMaster.fm_mult_prod_close_one
#print axioms HolidayFloquetMathieuParametricResMaster.fm_mu1_abs_gt_one
#print axioms HolidayFloquetMathieuParametricResMaster.fm_mu2_abs_lt_one
#print axioms HolidayFloquetMathieuParametricResMaster.fm_floquet_exp_pos
#print axioms HolidayFloquetMathieuParametricResMaster.fm_wall_avg_amp_one
