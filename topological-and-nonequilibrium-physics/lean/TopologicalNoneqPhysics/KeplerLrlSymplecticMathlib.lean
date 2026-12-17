import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKeplerLrlSymplecticMaster

theorem vis_viva_e06_periapsis_exact : (1 / 2 : ℝ) * 2 ^ 2 - 1 / 0.4 = -0.5 := by
  ring

theorem lrl_eccentricity_identity_e06 : (1 : ℝ) + 2 * (-0.5) * 0.8 ^ 2 = 0.6 ^ 2 := by
  ring

theorem kepler_third_law_a4_t8 : (8 : ℕ) ^ 2 = 4 ^ 3 := by
  ring

theorem kepler_third_law_a9_t27 : (27 : ℕ) ^ 2 = 9 ^ 3 := by
  ring

theorem hyperbolic_escape_energy_pos : (0 : ℝ) < (1 / 2) * 1.6 ^ 2 - 1 := by
  nlinarith

theorem escape_velocity_threshold_zero_energy (v2 mu r : ℝ) (hr : r ≠ 0) (h : v2 = 2 * mu / r) : (1 / 2) * v2 - mu / r = 0 := by
  simp_all; ring

theorem bound_orbit_lrl_lt_one (E L2 : ℝ) (hE : E < 0) (hL : 0 < L2) : 1 + 2 * E * L2 < 1 := by
  nlinarith

theorem hyperbolic_orbit_lrl_gt_one (E L2 : ℝ) (hE : 0 < E) (hL : 0 < L2) : 1 < 1 + 2 * E * L2 := by
  aesop

theorem angular_momentum_2d_cross_antisym (x y vx vy : ℝ) : (x * vy - y * vx) + (y * vx - x * vy) = 0 := by
  ring

theorem vis_viva_kinetic_hasDerivAt (v : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2) * x ^ 2) v v := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kepler_periapsis_apoapsis_sum_2a (a e : ℝ) : a * (1 - e) + a * (1 + e) = 2 * a := by
  ring

theorem kepler_semi_minor_sq_identity (a e : ℝ) : a * (1 - e) * (a * (1 + e)) = a ^ 2 * (1 - e ^ 2) := by
  ring

theorem kepler_vis_viva_circular_energy (r mu : ℝ) (hr : r ≠ 0) :
    (1 / 2 : ℝ) * (mu / r) - mu / r = -mu / (2 * r) := by
  field_simp
  ring

theorem kepler_escape_speed_sq_twice_circular (mu r : ℝ) :
    2 * (mu / r) = (2 * mu) / r := by
  ring

theorem kepler_third_law_a1_t1 :
    (1 : ℕ) ^ 2 = 1 ^ 3 := by
  norm_num

theorem kepler_e06_periapsis_apoapsis :
    (1 : ℝ) - 0.6 = 0.4 ∧ (1 : ℝ) + 0.6 = 1.6 := by
  constructor <;> norm_num

end HolidayKeplerLrlSymplecticMaster

#print axioms HolidayKeplerLrlSymplecticMaster.vis_viva_e06_periapsis_exact
#print axioms HolidayKeplerLrlSymplecticMaster.lrl_eccentricity_identity_e06
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_third_law_a4_t8
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_third_law_a9_t27
#print axioms HolidayKeplerLrlSymplecticMaster.hyperbolic_escape_energy_pos
#print axioms HolidayKeplerLrlSymplecticMaster.escape_velocity_threshold_zero_energy
#print axioms HolidayKeplerLrlSymplecticMaster.bound_orbit_lrl_lt_one
#print axioms HolidayKeplerLrlSymplecticMaster.hyperbolic_orbit_lrl_gt_one
#print axioms HolidayKeplerLrlSymplecticMaster.angular_momentum_2d_cross_antisym
#print axioms HolidayKeplerLrlSymplecticMaster.vis_viva_kinetic_hasDerivAt
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_periapsis_apoapsis_sum_2a
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_semi_minor_sq_identity
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_vis_viva_circular_energy
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_escape_speed_sq_twice_circular
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_third_law_a1_t1
#print axioms HolidayKeplerLrlSymplecticMaster.kepler_e06_periapsis_apoapsis
