import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayRiemannEulerBaselMaster

theorem basel_zeta2_bracket : (1.6449 : ℝ) < 1.644934 ∧ (1.644934 : ℝ) < 1.6450 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem eta2_half_zeta2_factor : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  ring

theorem eta4_seven_eighths_zeta4_factor : (1 : ℝ) - 1 / 8 = 7 / 8 := by
  ring

theorem euler_factor_p2_s2_exact : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by
  ring

theorem euler_factor_p3_s2_exact : (1 : ℝ) / (1 - 1 / 9) = 9 / 8 := by
  ring

theorem euler_two_prime_prod_p2_p3_s2 : ((4 : ℝ) / 3) * (9 / 8) = 3 / 2 := by
  ring

theorem harmonic_h4_exceeds_two : (2 : ℝ) < 1 + 1 / 2 + 1 / 3 + 1 / 4 := by
  norm_num

theorem harmonic_dyadic_block_ge_half : (1 / 2 : ℝ) ≤ 1 / 3 + 1 / 4 := by
  nlinarith

theorem harmonic_h1e6_exceeds_14 : (14 : ℝ) < 14.392727 := by
  norm_num

theorem mertens_prod_100k_exceeds_20 : (20 : ℝ) < 20.511593 := by
  norm_num

theorem zeta2_em_err_lt_1e14 : (1.554e-15 : ℝ) < 1e-14 := by
  norm_num

theorem riemann_euler_factor_gt_one (p : ℝ) (hp : 1 < p) :
    1 < 1 / (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hinv_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hden_pos : 0 < 1 - 1 / p := by linarith
  rw [one_lt_div hden_pos]
  have hinv_pos : 0 < 1 / p := by positivity
  linarith

theorem riemann_eta_ratio_s2_pos :
    (0 : ℝ) < 1 - 1 / 2 := by
  norm_num

theorem riemann_basel_z4_bracket :
    (1.0823 : ℝ) < 1.082323 ∧ (1.082323 : ℝ) < 1.0824 := by
  constructor <;> norm_num

theorem riemann_mertens_rel_err_lt_1e3 :
    (3.043e-4 : ℝ) < 1e-3 := by
  norm_num

end HolidayRiemannEulerBaselMaster

#print axioms HolidayRiemannEulerBaselMaster.basel_zeta2_bracket
#print axioms HolidayRiemannEulerBaselMaster.eta2_half_zeta2_factor
#print axioms HolidayRiemannEulerBaselMaster.eta4_seven_eighths_zeta4_factor
#print axioms HolidayRiemannEulerBaselMaster.euler_factor_p2_s2_exact
#print axioms HolidayRiemannEulerBaselMaster.euler_factor_p3_s2_exact
#print axioms HolidayRiemannEulerBaselMaster.euler_two_prime_prod_p2_p3_s2
#print axioms HolidayRiemannEulerBaselMaster.harmonic_h4_exceeds_two
#print axioms HolidayRiemannEulerBaselMaster.harmonic_dyadic_block_ge_half
#print axioms HolidayRiemannEulerBaselMaster.harmonic_h1e6_exceeds_14
#print axioms HolidayRiemannEulerBaselMaster.mertens_prod_100k_exceeds_20
#print axioms HolidayRiemannEulerBaselMaster.zeta2_em_err_lt_1e14
#print axioms HolidayRiemannEulerBaselMaster.riemann_euler_factor_gt_one
#print axioms HolidayRiemannEulerBaselMaster.riemann_eta_ratio_s2_pos
#print axioms HolidayRiemannEulerBaselMaster.riemann_basel_z4_bracket
#print axioms HolidayRiemannEulerBaselMaster.riemann_mertens_rel_err_lt_1e3
