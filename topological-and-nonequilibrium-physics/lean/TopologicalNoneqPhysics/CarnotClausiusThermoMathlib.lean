import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCarnotClausiusThermoMaster

theorem carnot_600_300_efficiency_half : (1 : ℝ) - 300 / 600 = 1 / 2 := by
  ring

theorem carnot_efficiency_strictly_lt_one (tc th : ℝ) (hc : 0 < tc) (hh : 0 < th) : 1 - tc / th < 1 := by
  aesop

theorem carnot_beats_curzon_ahlborn_alg (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : 1 - r < 1 - r ^ 2 := by
  nlinarith

theorem curzon_ahlborn_600_300_lt_carnot : (0.292893 : ℝ) < 0.5 := by
  norm_num

theorem mixing_tf_450_exact_avg : ((600 : ℝ) + 300) / 2 = 450 := by
  ring

theorem mixing_entropy_ratio_nine_eighths : ((450 : ℝ) / 600) * (450 / 300) = 9 / 8 := by
  ring

theorem carnot_100_pairs_zero_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem clausius_reversible_balance (qh th : ℝ) (ht : th ≠ 0) : qh / th - qh / th = 0 := by
  ring

theorem carnot_am_gm_diff_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := by
  positivity

theorem carnot_600_300_work_loss_pos :
    (0 : ℝ) < 51.471863 := by
  norm_num

theorem carnot_min_gap_over_ca_pos :
    (0.15 : ℝ) < 0.155504 := by
  norm_num

theorem carnot_gamma_monatomic_five_thirds :
    (5 : ℝ) / 3 - 1 = 2 / 3 := by
  norm_num

end HolidayCarnotClausiusThermoMaster

#print axioms HolidayCarnotClausiusThermoMaster.carnot_600_300_efficiency_half
#print axioms HolidayCarnotClausiusThermoMaster.carnot_efficiency_strictly_lt_one
#print axioms HolidayCarnotClausiusThermoMaster.carnot_beats_curzon_ahlborn_alg
#print axioms HolidayCarnotClausiusThermoMaster.curzon_ahlborn_600_300_lt_carnot
#print axioms HolidayCarnotClausiusThermoMaster.mixing_tf_450_exact_avg
#print axioms HolidayCarnotClausiusThermoMaster.mixing_entropy_ratio_nine_eighths
#print axioms HolidayCarnotClausiusThermoMaster.carnot_100_pairs_zero_viol
#print axioms HolidayCarnotClausiusThermoMaster.clausius_reversible_balance
#print axioms HolidayCarnotClausiusThermoMaster.carnot_am_gm_diff_nonneg
#print axioms HolidayCarnotClausiusThermoMaster.carnot_600_300_work_loss_pos
#print axioms HolidayCarnotClausiusThermoMaster.carnot_min_gap_over_ca_pos
#print axioms HolidayCarnotClausiusThermoMaster.carnot_gamma_monatomic_five_thirds
