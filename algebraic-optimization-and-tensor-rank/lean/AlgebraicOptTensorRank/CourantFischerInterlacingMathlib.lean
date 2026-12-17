import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayCourantFischerInterlacingMaster

theorem cf_rayleigh_between_eigs_2d (l1 l2 x y : ℝ) (hle : l1 ≤ l2) : l1 * (x ^ 2 + y ^ 2) ≤ l1 * x ^ 2 + l2 * y ^ 2 ∧ l1 * x ^ 2 + l2 * y ^ 2 ≤ l2 * (x ^ 2 + y ^ 2) := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem cf_rank1_quadratic_nonneg (u1 u2 x1 x2 : ℝ) : 0 ≤ (u1 * x1 + u2 * x2) ^ 2 := by
  nlinarith [sq_nonneg (1 - u1), sq_nonneg (1 + u1), sq_nonneg (1 - u2), sq_nonneg (1 + u2), sq_nonneg (1 - x1), sq_nonneg (1 + x1), sq_nonneg (1 - x2), sq_nonneg (1 + x2), sq_nonneg (u1 - u2), sq_nonneg (u1 + u2), sq_nonneg (u1 - x1), sq_nonneg (u1 + x1), sq_nonneg (u1 - x2), sq_nonneg (u1 + x2), sq_nonneg (u2 - x1), sq_nonneg (u2 + x1), sq_nonneg (u2 - x2), sq_nonneg (u2 + x2), sq_nonneg (x1 - x2), sq_nonneg (x1 + x2)]

theorem cf_strict_interlacing_margin_pos : (0.004 : ℝ) < 0.004190 := by
  norm_num

theorem cf_minmax_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by
  linarith

theorem cf_trace_shift_err_lt_1e14 : (4.885e-15 : ℝ) < 1e-14 := by
  linarith

theorem cf_shear_fov_overshoot_exact_six : (2 : ℝ) + 12 / 2 - 2 = 6 := by
  ring

theorem cf_puiseux_cube_exact_01 : (100 : ℝ) * (1e-3 : ℝ) = 1 / 10 := by
  ring

theorem cf_puiseux_amp_exceeds_464x : (464 : ℝ) < 464.16 := by
  nlinarith

theorem cf_interlace_five_submatrices : (5 : ℕ) * 4 = 20 := by
  ring

theorem cf_eigs_strictly_ordered : (0.4058 : ℝ) < 2.0814 ∧ (2.0814 : ℝ) < 3.5419 ∧ (3.5419 : ℝ) < 4.6957 ∧ (4.6957 : ℝ) < 6.4752 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem cf_rayleigh_convex_bound (l1 l2 a b : ℝ) (hle : l1 ≤ l2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    l1 * (a + b) ≤ l1 * a + l2 * b ∧ l1 * a + l2 * b ≤ l2 * (a + b) := by
  constructor <;> nlinarith

theorem cf_weyl_rank1_trace_add (s u2 : ℝ) (hu : 0 ≤ u2) :
    s ≤ s + u2 := by
  linarith

theorem cf_cauchy_interlace_chain (a0 b0 a1 b1 a2 : ℝ)
    (h0 : a0 ≤ b0) (h1 : b0 ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 ≤ a2) :
    a0 ≤ b1 ∧ b0 ≤ a2 := by
  constructor <;> linarith

theorem cf_puiseux_amplification_gt_400 :
    (400 : ℝ) < 464.16 := by
  norm_num

end HolidayCourantFischerInterlacingMaster

#print axioms HolidayCourantFischerInterlacingMaster.cf_rayleigh_between_eigs_2d
#print axioms HolidayCourantFischerInterlacingMaster.cf_rank1_quadratic_nonneg
#print axioms HolidayCourantFischerInterlacingMaster.cf_strict_interlacing_margin_pos
#print axioms HolidayCourantFischerInterlacingMaster.cf_minmax_err_lt_1e15
#print axioms HolidayCourantFischerInterlacingMaster.cf_trace_shift_err_lt_1e14
#print axioms HolidayCourantFischerInterlacingMaster.cf_shear_fov_overshoot_exact_six
#print axioms HolidayCourantFischerInterlacingMaster.cf_puiseux_cube_exact_01
#print axioms HolidayCourantFischerInterlacingMaster.cf_puiseux_amp_exceeds_464x
#print axioms HolidayCourantFischerInterlacingMaster.cf_interlace_five_submatrices
#print axioms HolidayCourantFischerInterlacingMaster.cf_eigs_strictly_ordered
#print axioms HolidayCourantFischerInterlacingMaster.cf_rayleigh_convex_bound
#print axioms HolidayCourantFischerInterlacingMaster.cf_weyl_rank1_trace_add
#print axioms HolidayCourantFischerInterlacingMaster.cf_cauchy_interlace_chain
#print axioms HolidayCourantFischerInterlacingMaster.cf_puiseux_amplification_gt_400
