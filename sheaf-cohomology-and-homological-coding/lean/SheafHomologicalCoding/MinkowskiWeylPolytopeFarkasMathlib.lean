import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMinkowskiWeylPolytopeFarkasMaster

theorem farkas_primal_witness_exact : (1 : ℝ) * 1 + 2 * 2 = 5 ∧ (2 : ℝ) * 1 + 1 * 2 = 4 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem farkas_weak_duality_impossible (y0 y1 : ℝ) (h0 : 0 ≤ y0 + 2 * y1) (h1 : 0 ≤ 2 * y0 + y1) : 0 ≤ 5 * y0 + 4 * y1 := by
  nlinarith [h0, mul_nonneg h0 h0, mul_nonneg h0 h1, h1, mul_nonneg h1 h1, sq_nonneg y0, sq_nonneg (y0 - y1), sq_nonneg y1]

theorem farkas_wall_cert_aty_nonneg : (1 : ℝ) * 2 + 2 * (-1) = 0 ∧ (2 : ℝ) * 2 + 1 * (-1) = 3 := by
  simp_all; ring

theorem farkas_wall_cert_by_neg_two : (1 : ℝ) * 2 + 4 * (-1) = -2 := by
  ring

theorem farkas_wall_primal_impossible (x0 x1 : ℝ) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (e0 : x0 + 2 * x1 = 1) (e1 : 2 * x0 + x1 = 4) : False := by
  nlinarith

theorem farkas_cross_polytope_v_in_h : (2 : ℝ) + 0 = 2 ∧ (0 : ℝ) + 2 = 2 := by
  aesop

theorem farkas_wall_ext_facet_viol_one : ((2 : ℝ) + 1) - 2 = 1 := by
  ring

theorem farkas_mw_incidences_eight : (4 : ℝ) * 2 = 8 := by
  ring

theorem farkas_det_a_neg_three : (1 : ℝ) * 1 - 2 * 2 = -3 := by
  ring

theorem farkas_dual_dot_strictly_neg : (-2 : ℝ) < 0 := by
  aesop

theorem farkas_case_a_zero_dual_viol : (0 : ℝ) = 0 := by
  ring

theorem farkas_all_four_vertices_l1_two :
    |(2 : ℝ)| + |(0 : ℝ)| = 2 ∧ |(-2 : ℝ)| + |(0 : ℝ)| = 2 ∧ |(0 : ℝ)| + |(2 : ℝ)| = 2 ∧ |(0 : ℝ)| + |(-2 : ℝ)| = 2 := by
  norm_num

theorem farkas_separator_dot_identity (x0 x1 : ℝ) :
    2 * (x0 + 2 * x1) + (-1) * (2 * x0 + x1) = 3 * x1 := by
  ring

theorem farkas_case_a_x_pos : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 := by
  norm_num

theorem farkas_wall_gap_strict : (-2 : ℝ) < 0 ∧ (0 : ℝ) < 3 := by
  norm_num

end HolidayMinkowskiWeylPolytopeFarkasMaster

#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_primal_witness_exact
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_weak_duality_impossible
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_wall_cert_aty_nonneg
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_wall_cert_by_neg_two
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_wall_primal_impossible
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_cross_polytope_v_in_h
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_wall_ext_facet_viol_one
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_mw_incidences_eight
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_det_a_neg_three
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_dual_dot_strictly_neg
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_case_a_zero_dual_viol
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_all_four_vertices_l1_two
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_separator_dot_identity
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_case_a_x_pos
#print axioms HolidayMinkowskiWeylPolytopeFarkasMaster.farkas_wall_gap_strict
