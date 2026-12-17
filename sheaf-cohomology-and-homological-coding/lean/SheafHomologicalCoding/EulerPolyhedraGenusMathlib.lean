import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayEulerPolyhedraGenusMaster

theorem euler_c60_fullerene_chi_two : (60 : ℤ) - 90 + 32 = 2 := by
  ring

theorem euler_c60_pentagon_hexagon_edges : (12 : ℕ) * 5 + 20 * 6 = 2 * 90 := by
  ring

theorem euler_torus_m_grid_chi_zero (m : ℤ) : m ^ 2 - 3 * m ^ 2 + 2 * m ^ 2 = 0 := by
  ring

theorem euler_double_torus_g2_chi_neg_two : (29 : ℤ) - 93 + 62 = -2 := by
  ring

theorem euler_k7_toroidal_chi_zero : (7 : ℤ) - 21 + 14 = 0 := by
  ring

theorem euler_k7_exceeds_planar_bound_by_6 : (21 : ℕ) - (3 * 7 - 6) = 6 := by
  ring

theorem euler_k7_saturates_torus_edge_bound : (3 : ℕ) * 7 = 21 := by
  ring

theorem descartes_c60_defect_four_pi_coeff : (60 : ℝ) * (2 - (3 / 5 + 4 / 3)) = 4 := by
  ring

theorem descartes_cube_defect_four_pi_coeff : (8 : ℝ) * (2 - 3 / 2) = 4 := by
  ring

theorem euler_platonic_five_chi_two :
    (4 : ℤ) - 6 + 4 = 2 ∧ (8 : ℤ) - 12 + 6 = 2 ∧ (6 : ℤ) - 12 + 8 = 2 ∧
    (20 : ℤ) - 30 + 12 = 2 ∧ (12 : ℤ) - 30 + 20 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem euler_torus_genus_one_chi_zero :
    (2 : ℤ) - 2 * 1 = 0 := by
  norm_num

theorem euler_double_torus_genus_two_chi :
    (2 : ℤ) - 2 * 2 = -2 := by
  norm_num

theorem euler_c60_defect_err_lt_1e13 :
    (1.776e-14 : ℝ) < 1e-13 := by
  norm_num

end HolidayEulerPolyhedraGenusMaster

#print axioms HolidayEulerPolyhedraGenusMaster.euler_c60_fullerene_chi_two
#print axioms HolidayEulerPolyhedraGenusMaster.euler_c60_pentagon_hexagon_edges
#print axioms HolidayEulerPolyhedraGenusMaster.euler_torus_m_grid_chi_zero
#print axioms HolidayEulerPolyhedraGenusMaster.euler_double_torus_g2_chi_neg_two
#print axioms HolidayEulerPolyhedraGenusMaster.euler_k7_toroidal_chi_zero
#print axioms HolidayEulerPolyhedraGenusMaster.euler_k7_exceeds_planar_bound_by_6
#print axioms HolidayEulerPolyhedraGenusMaster.euler_k7_saturates_torus_edge_bound
#print axioms HolidayEulerPolyhedraGenusMaster.descartes_c60_defect_four_pi_coeff
#print axioms HolidayEulerPolyhedraGenusMaster.descartes_cube_defect_four_pi_coeff
#print axioms HolidayEulerPolyhedraGenusMaster.euler_platonic_five_chi_two
#print axioms HolidayEulerPolyhedraGenusMaster.euler_torus_genus_one_chi_zero
#print axioms HolidayEulerPolyhedraGenusMaster.euler_double_torus_genus_two_chi
#print axioms HolidayEulerPolyhedraGenusMaster.euler_c60_defect_err_lt_1e13
