import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.LevinsonToeplitzSzego

theorem levinson_pred_error_monotone_decr (e k : ℝ) (he : 0 ≤ e) (hk : k ^ 2 ≤ 1) : e * (1 - k ^ 2) ≤ e := by
  nlinarith

theorem levinson_pred_error_pos_iff_schur (e k : ℝ) (he : 0 < e) (hk : k ^ 2 < 1) : 0 < e * (1 - k ^ 2) := by
  aesop

theorem levinson_indefinite_refl_gt_one_neg_err (e k : ℝ) (he : 0 < e) (hk : 1 < k ^ 2) : e * (1 - k ^ 2) < 0 := by
  nlinarith

theorem toeplitz_2x2_spd_det (r0 r1 : ℝ) (h : r1 ^ 2 < r0 ^ 2) : 0 < r0 ^ 2 - r1 ^ 2 := by
  aesop

theorem schur_reflection_bound_margin (k : ℝ) (h : k ^ 2 < 1) : 0 < 1 - k ^ 2 := by
  aesop

theorem toeplitz_persymmetry_2x2_diag (r0 : ℝ) : r0 - r0 = 0 := by
  ring

theorem szego_pred_error_drop_nonneg (e k : ℝ) (he : 0 ≤ e) : 0 ≤ e * k ^ 2 := by
  nlinarith [he, mul_nonneg he he, sq_nonneg (e - k), sq_nonneg (e + k), sq_nonneg (e - e ^ 2), sq_nonneg (e + e ^ 2), sq_nonneg (e - e * k), sq_nonneg (e + e * k), sq_nonneg (e - k ^ 2), sq_nonneg (e + k ^ 2), sq_nonneg (k - e ^ 2), sq_nonneg (k + e ^ 2), sq_nonneg (k - e * k), sq_nonneg (k + e * k), sq_nonneg (k - k ^ 2), sq_nonneg (k + k ^ 2), sq_nonneg (e ^ 2 - e * k), sq_nonneg (e ^ 2 + e * k), sq_nonneg (e ^ 2 - k ^ 2), sq_nonneg (e ^ 2 + k ^ 2), sq_nonneg (e * k - k ^ 2), sq_nonneg (e * k + k ^ 2)]

theorem szego_factor_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * k) k := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem levinson_two_step_pred_error_pos (e k1 k2 : ℝ) (he : 0 < e) (h1 : k1 ^ 2 < 1) (h2 : k2 ^ 2 < 1) :
    0 < e * (1 - k1 ^ 2) * (1 - k2 ^ 2) := by
  have ha : 0 < 1 - k1 ^ 2 := by linarith
  have hb : 0 < 1 - k2 ^ 2 := by linarith
  positivity

theorem levinson_two_step_pred_error_monotone (e k1 k2 : ℝ) (he : 0 ≤ e) (h1 : k1 ^ 2 ≤ 1) (h2 : k2 ^ 2 ≤ 1) :
    e * (1 - k1 ^ 2) * (1 - k2 ^ 2) ≤ e := by
  have ha : 0 ≤ 1 - k1 ^ 2 := by linarith
  have h0 : 0 ≤ e * (1 - k1 ^ 2) := mul_nonneg he ha
  have hstep1 : e * (1 - k1 ^ 2) ≤ e := by nlinarith [sq_nonneg k1]
  have hstep2 : e * (1 - k1 ^ 2) * (1 - k2 ^ 2) ≤ e * (1 - k1 ^ 2) := by nlinarith [sq_nonneg k2]
  linarith

theorem szego_kms_det_pos (rho : ℝ) (h : rho ^ 2 < 1) :
    0 < (1 - rho ^ 2) ^ 3 := by
  have h1 : 0 < 1 - rho ^ 2 := by linarith
  positivity

theorem toeplitz_schur_complement_identity (r0 r1 : ℝ) (h0 : r0 ≠ 0) :
    r0 - r1 ^ 2 / r0 = (r0 ^ 2 - r1 ^ 2) / r0 := by
  field_simp

end HarmonicFramesPhaseless.LevinsonToeplitzSzego

#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.levinson_pred_error_monotone_decr
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.levinson_pred_error_pos_iff_schur
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.levinson_indefinite_refl_gt_one_neg_err
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.toeplitz_2x2_spd_det
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.schur_reflection_bound_margin
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.toeplitz_persymmetry_2x2_diag
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.szego_pred_error_drop_nonneg
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.szego_factor_hasDerivAt
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.levinson_two_step_pred_error_pos
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.levinson_two_step_pred_error_monotone
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.szego_kms_det_pos
#print axioms HarmonicFramesPhaseless.LevinsonToeplitzSzego.toeplitz_schur_complement_identity
