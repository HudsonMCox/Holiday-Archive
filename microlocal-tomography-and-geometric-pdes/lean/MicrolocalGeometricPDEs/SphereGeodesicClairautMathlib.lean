import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.SphereGeodesicClairaut

theorem sphere_60deg_parallel_vs_geodesic_ratio_15 : (1 / 2 : ℝ) / (1 / 3) = 3 / 2 := by
  ring

theorem sphere_60deg_antipodal_lon_dot_half : (-1 / 2 : ℝ) * (1 / 2) + (3 / 4) = 1 / 2 := by
  ring

theorem clairaut_great_circle_exact_invariant (ct st ca : ℝ) (h : ct ^ 2 + st ^ 2 = 1) : ct * (ct * ca) - (st * ca) * (-st) = ca := by
  linear_combination (ca) * h

theorem sphere_great_circle_unit_speed (ct st ca sa : ℝ) (h1 : ct ^ 2 + st ^ 2 = 1) (h2 : ca ^ 2 + sa ^ 2 = 1) : (-st) ^ 2 + (ct * ca) ^ 2 + (ct * sa) ^ 2 = 1 := by
  ring_nf at *
  nlinarith

theorem girard_octant_area_half_pi_coeff : (3 : ℝ) * (1 / 2) - 1 = 1 / 2 := by
  ring

theorem girard_octant_one_eighth_sphere : (4 : ℝ) / 8 = 1 / 2 := by
  ring

theorem sphere_chord_60deg_unit_length_sq : ((1 / 2 : ℝ) - (-1 / 2)) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by
  ring

theorem sphere_chord_midpoint_leaves_sphere : (0 : ℝ) ^ 2 + 0 ^ 2 + (3 / 4) < 1 := by
  nlinarith

theorem sphere_chord_radius_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem sphere_girard_excess_pos (a b c : ℝ) (h : 3.141593 < a + b + c) :
    0 < a + b + c - 3.141593 := by
  linarith

end MicrolocalGeometricPDEs.SphereGeodesicClairaut

#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_60deg_parallel_vs_geodesic_ratio_15
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_60deg_antipodal_lon_dot_half
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.clairaut_great_circle_exact_invariant
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_great_circle_unit_speed
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.girard_octant_area_half_pi_coeff
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.girard_octant_one_eighth_sphere
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_chord_60deg_unit_length_sq
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_chord_midpoint_leaves_sphere
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_chord_radius_hasDerivAt
#print axioms MicrolocalGeometricPDEs.SphereGeodesicClairaut.sphere_girard_excess_pos
