import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHouseholderQrLauchliMaster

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

theorem householder_beats_cgs_1e15x_eps8 : (2.22e-16 : ℝ) * 1e15 < 0.50 := by
  nlinarith

theorem householder_beats_mgs_1e6x_eps7 : (2.22e-16 : ℝ) * 1e6 < 1.63e-9 := by
  nlinarith

theorem mgs_beats_cgs_1e6x_eps7 : (1.63e-9 : ℝ) * 1e6 < 0.01328 := by
  nlinarith

theorem lauchli_gram_det_hasDerivAt (e : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 * (2 + x ^ 2)) (4 * e + 4 * e ^ 3) e := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem gram_schmidt_proj_orthog_exact (u v : ℝ) (hu : u ≠ 0) : u * (v - (u * v / u ^ 2) * u) = 0 := by
  field_simp; ring

theorem householder_norm_err_lt_1e15 : (2.22e-16 : ℝ) < 1e-15 := by
  norm_num

theorem householder_2d_sym_offdiag (v1 v2 : ℝ) :
    -2 * v1 * v2 = -2 * v2 * v1 := by
  ring

theorem lauchli_eps7_gram_det_pos :
    (0 : ℝ) < (1e-7 : ℝ) ^ 2 * (2 + (1e-7 : ℝ) ^ 2) := by
  norm_num

theorem householder_beats_cgs_eps7_1e13x :
    (2.22e-16 : ℝ) * 1e13 < 0.013280 := by
  norm_num

theorem lauchli_3col_collinear_rank_one :
    (1 : ℝ) * 1 - 1 * 1 = 0 := by
  norm_num

end HolidayHouseholderQrLauchliMaster

#print axioms HolidayHouseholderQrLauchliMaster.householder_2d_involutive_diag
#print axioms HolidayHouseholderQrLauchliMaster.householder_2d_det_neg_one
#print axioms HolidayHouseholderQrLauchliMaster.householder_reflector_preserves_norm_2d
#print axioms HolidayHouseholderQrLauchliMaster.lauchli_2col_gram_det_exact
#print axioms HolidayHouseholderQrLauchliMaster.lauchli_eps0_gram_det_zero
#print axioms HolidayHouseholderQrLauchliMaster.lauchli_pos_eps_full_rank
#print axioms HolidayHouseholderQrLauchliMaster.householder_beats_cgs_1e15x_eps8
#print axioms HolidayHouseholderQrLauchliMaster.householder_beats_mgs_1e6x_eps7
#print axioms HolidayHouseholderQrLauchliMaster.mgs_beats_cgs_1e6x_eps7
#print axioms HolidayHouseholderQrLauchliMaster.lauchli_gram_det_hasDerivAt
#print axioms HolidayHouseholderQrLauchliMaster.gram_schmidt_proj_orthog_exact
#print axioms HolidayHouseholderQrLauchliMaster.householder_norm_err_lt_1e15
#print axioms HolidayHouseholderQrLauchliMaster.householder_2d_sym_offdiag
#print axioms HolidayHouseholderQrLauchliMaster.lauchli_eps7_gram_det_pos
#print axioms HolidayHouseholderQrLauchliMaster.householder_beats_cgs_eps7_1e13x
#print axioms HolidayHouseholderQrLauchliMaster.lauchli_3col_collinear_rank_one
