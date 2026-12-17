import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium

theorem egregium_cat_hel_det_sff_equal : (-1 : ℝ) * 1 - 0 ^ 2 = 0 * 0 - (-1) ^ 2 := by
  ring

theorem egregium_minimal_cat_mean_zero (E : ℝ) : E * 1 + E * (-1) = 0 := by
  ring

theorem egregium_minimal_hel_mean_zero (E : ℝ) : E * 0 + E * 0 = 0 := by
  ring

theorem egregium_sff_diff_sq_three : ((-1 : ℝ) - 0) ^ 2 + (0 - (-1)) ^ 2 + (1 - 0) ^ 2 = 3 := by
  ring

theorem egregium_cyl_zero_gauss_curv : (0 : ℝ) * (-1) - 0 ^ 2 = 0 := by
  ring

theorem egregium_wall_sphere_plane_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem egregium_wall_mercator_60_four : 1 / ((1 / 2 : ℝ) ^ 2) = 4 := by
  ring

theorem egregium_cosh_fourth_hasDerivAt (c : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4) (4 * c ^ 3) c := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem egregium_cat_hel_k_equal (E : ℝ) (hE : E ≠ 0) :
    ((-1 : ℝ) * 1 - 0 ^ 2) / (E * E) = (0 * 0 - (-1) ^ 2) / (E * E) := by
  ring

theorem egregium_mercator_scale_two : 1 / (1 / 2 : ℝ) = 2 := by
  norm_num

theorem egregium_cyl_mean_nonzero : (-1 / 2 : ℝ) ≠ 0 := by
  norm_num

end MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium

#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_cat_hel_det_sff_equal
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_minimal_cat_mean_zero
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_minimal_hel_mean_zero
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_sff_diff_sq_three
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_cyl_zero_gauss_curv
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_wall_sphere_plane_gap_one
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_wall_mercator_60_four
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_cosh_fourth_hasDerivAt
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_cat_hel_k_equal
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_mercator_scale_two
#print axioms MicrolocalGeometricPDEs.GaussCodazziTheoremaEgregium.egregium_cyl_mean_nonzero
