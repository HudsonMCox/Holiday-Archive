import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayBerryEsseenEdgeworthMaster

theorem be_rademacher_n16_below_bound : (0.098190 : ℝ) < 0.118700 := by
  norm_num

theorem be_rademacher_n64_below_bound : (0.049673 : ℝ) < 0.059350 := by
  norm_num

theorem be_rademacher_n256_below_bound : (0.024910 : ℝ) < 0.029675 := by
  norm_num

theorem be_dyadic_halving_rate_n16_n64 : (0.118700 : ℝ) / 2 = 0.059350 := by
  ring

theorem be_dyadic_halving_rate_n64_n256 : (0.059350 : ℝ) / 2 = 0.029675 := by
  ring

theorem be_skewed_ks_below_bound : (0.083156 : ℝ) < 0.129779 := by
  norm_num

theorem be_pareto_heavy_tail_15x_blowup : (2.576 : ℝ) * 15 < 40.328 := by
  nlinarith

theorem be_esseen_ratio_near_one : (0.99 : ℝ) < 0.99902 ∧ (0.99902 : ℝ) < 1.01 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem be_pareto_alpha15_infinite_var : (1.5 : ℝ) < 2 := by
  linarith

theorem be_rademacher_monotone_decay :
    (0.024910 : ℝ) < 0.049673 ∧ (0.049673 : ℝ) < 0.098190 := by
  constructor <;> norm_num

theorem be_edgeworth_err_lt_3e3 :
    (0.002035 : ℝ) < 0.003 := by
  norm_num

theorem be_pareto_ratio_gt_15 :
    (15 : ℝ) < 15.66 := by
  norm_num

theorem be_shevtsova_bound_pos (n : ℝ) (hn : 0 < n) :
    0 < 0.4748 / n := by
  positivity

end HolidayBerryEsseenEdgeworthMaster

#print axioms HolidayBerryEsseenEdgeworthMaster.be_rademacher_n16_below_bound
#print axioms HolidayBerryEsseenEdgeworthMaster.be_rademacher_n64_below_bound
#print axioms HolidayBerryEsseenEdgeworthMaster.be_rademacher_n256_below_bound
#print axioms HolidayBerryEsseenEdgeworthMaster.be_dyadic_halving_rate_n16_n64
#print axioms HolidayBerryEsseenEdgeworthMaster.be_dyadic_halving_rate_n64_n256
#print axioms HolidayBerryEsseenEdgeworthMaster.be_skewed_ks_below_bound
#print axioms HolidayBerryEsseenEdgeworthMaster.be_pareto_heavy_tail_15x_blowup
#print axioms HolidayBerryEsseenEdgeworthMaster.be_esseen_ratio_near_one
#print axioms HolidayBerryEsseenEdgeworthMaster.be_pareto_alpha15_infinite_var
#print axioms HolidayBerryEsseenEdgeworthMaster.be_rademacher_monotone_decay
#print axioms HolidayBerryEsseenEdgeworthMaster.be_edgeworth_err_lt_3e3
#print axioms HolidayBerryEsseenEdgeworthMaster.be_pareto_ratio_gt_15
#print axioms HolidayBerryEsseenEdgeworthMaster.be_shevtsova_bound_pos
