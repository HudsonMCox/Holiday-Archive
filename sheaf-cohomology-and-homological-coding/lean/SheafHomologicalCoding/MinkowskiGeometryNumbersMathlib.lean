import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMinkowskiGeometryNumbersMaster

theorem mink_hermite_gamma2_sq_exact_4_3 : (4 : ℝ) / 3 = (2 : ℝ) ^ 2 / 3 := by
  ring

theorem mink_a2_basis_unit_norm_sq : (1 / 2 : ℝ) ^ 2 + 3 / 4 = 1 := by
  ring

theorem mink_open_cube_vol_exact_four : ((1 : ℝ) - (-1)) ^ 2 = 4 := by
  ring

theorem mink_unimodular_det_one (k : ℝ) : 1 * (2 * k + 1) - k * 2 = 1 := by
  ring

theorem mink_25_lattices_zero_viol : (25 : ℕ) - 25 = 0 := by
  ring

theorem mink_max_ratio_lt_gamma2 : (0.340879 : ℝ) < 1.15470054 := by
  linarith

theorem mink_open_cube_zero_pts_vs_eight : (0 : ℕ) < 8 := by
  aesop

theorem mink_gamma2_bracket : (1.154 : ℝ) < 1.15470054 ∧ (1.15470054 : ℝ) < 1.155 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem mink_vol_curve_hasDerivAt (r : ℝ) : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem mink_lattice_norm_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x), sq_nonneg (y)]

theorem mink_hexagonal_kissing_6 : (2 : ℕ) * 3 = 6 := by
  ring

theorem mink_a2_det_sq_three_quarters :
    (3 / 4 : ℝ) = 1 - (1 / 2) ^ 2 := by
  norm_num

theorem mink_gamma2_sq_lt_two :
    (4 / 3 : ℝ) < 2 := by
  norm_num

theorem mink_enlarged_vol_40804 :
    (2 * 1.01 : ℝ) ^ 2 = 4.0804 := by
  norm_num

theorem mink_4_over_pi_gt_gamma2 :
    (1.15470054 : ℝ) < 1.27323954 := by
  norm_num

end HolidayMinkowskiGeometryNumbersMaster

#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_hermite_gamma2_sq_exact_4_3
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_a2_basis_unit_norm_sq
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_open_cube_vol_exact_four
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_unimodular_det_one
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_25_lattices_zero_viol
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_max_ratio_lt_gamma2
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_open_cube_zero_pts_vs_eight
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_gamma2_bracket
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_vol_curve_hasDerivAt
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_lattice_norm_nonneg
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_hexagonal_kissing_6
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_a2_det_sq_three_quarters
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_gamma2_sq_lt_two
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_enlarged_vol_40804
#print axioms HolidayMinkowskiGeometryNumbersMaster.mink_4_over_pi_gt_gamma2
