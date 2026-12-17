import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.HouseholderQrLauchli

theorem householder_2d_involutive_diag (v1 v2 : ℝ) (hn : v1 ^ 2 + v2 ^ 2 ≠ 0) : (1 - 2 * v1 ^ 2 / (v1 ^ 2 + v2 ^ 2)) ^ 2 + (-2 * v1 * v2 / (v1 ^ 2 + v2 ^ 2)) ^ 2 = 1 := by
  field_simp; ring

theorem householder_2d_det_neg_one (v1 v2 : ℝ) (hn : v1 ^ 2 + v2 ^ 2 ≠ 0) : (1 - 2 * v1 ^ 2 / (v1 ^ 2 + v2 ^ 2)) * (1 - 2 * v2 ^ 2 / (v1 ^ 2 + v2 ^ 2)) - (-2 * v1 * v2 / (v1 ^ 2 + v2 ^ 2)) ^ 2 = -1 := by
  field_simp; ring

theorem householder_reflector_preserves_norm_2d (v1 v2 x1 x2 : ℝ) (hn : v1 ^ 2 + v2 ^ 2 ≠ 0) : (x1 - 2 * (v1 * x1 + v2 * x2) / (v1 ^ 2 + v2 ^ 2) * v1) ^ 2 + (x2 - 2 * (v1 * x1 + v2 * x2) / (v1 ^ 2 + v2 ^ 2) * v2) ^ 2 = x1 ^ 2 + x2 ^ 2 := by
  field_simp; ring

theorem lauchli_2col_gram_det_exact (e : ℝ) : (1 + e ^ 2) ^ 2 - 1 ^ 2 = e ^ 2 * (2 + e ^ 2) := by
  ring

theorem lauchli_eps0_gram_det_zero : (1 + (0 : ℝ) ^ 2) ^ 2 - 1 ^ 2 = 0 := by
  ring

theorem lauchli_pos_eps_full_rank (e : ℝ) (he : e ≠ 0) : 0 < e ^ 2 * (2 + e ^ 2) := by
  positivity

theorem lauchli_gram_det_hasDerivAt (e : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 * (2 + x ^ 2)) (4 * e + 4 * e ^ 3) e := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gram_schmidt_proj_orthog_exact (u v : ℝ) (hu : u ≠ 0) : u * (v - (u * v / u ^ 2) * u) = 0 := by
  field_simp; ring

theorem householder_2d_sym_offdiag (v1 v2 : ℝ) :
    -2 * v1 * v2 = -2 * v2 * v1 := by
  ring

theorem lauchli_3col_collinear_rank_one :
    (1 : ℝ) * 1 - 1 * 1 = 0 := by
  norm_num

end HarmonicFramesPhaseless.HouseholderQrLauchli

#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.householder_2d_involutive_diag
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.householder_2d_det_neg_one
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.householder_reflector_preserves_norm_2d
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.lauchli_2col_gram_det_exact
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.lauchli_eps0_gram_det_zero
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.lauchli_pos_eps_full_rank
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.lauchli_gram_det_hasDerivAt
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.gram_schmidt_proj_orthog_exact
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.householder_2d_sym_offdiag
#print axioms HarmonicFramesPhaseless.HouseholderQrLauchli.lauchli_3col_collinear_rank_one
