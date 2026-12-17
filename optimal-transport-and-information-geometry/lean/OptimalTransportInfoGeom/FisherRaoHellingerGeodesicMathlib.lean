import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.FisherRaoHellingerGeodesic

theorem fr_simplex_sum_25_25 : (16 : ℝ) / 25 + 9 / 25 = 1 := by
  ring

theorem fr_bhattacharyya_24_25 : (4 / 5 : ℝ) * (3 / 5) + (3 / 5) * (4 / 5) = 24 / 25 := by
  ring

theorem fr_hellinger_sq_1_25 : (1 : ℝ) - 24 / 25 = (1 / 5) ^ 2 := by
  ring

theorem fr_sphere_norm_one : (4 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2 = 1 := by
  ring

theorem fr_hellinger_chord_sq (u1 u2 v1 v2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1) : ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) / 2 = 1 - (u1 * v1 + u2 * v2) := by
  ring_nf at *
  nlinarith

theorem fr_bc_lt_one : (24 : ℝ) / 25 < 1 := by norm_num

end OptimalTransportInfoGeom.FisherRaoHellingerGeodesic

#print axioms OptimalTransportInfoGeom.FisherRaoHellingerGeodesic.fr_simplex_sum_25_25
#print axioms OptimalTransportInfoGeom.FisherRaoHellingerGeodesic.fr_bhattacharyya_24_25
#print axioms OptimalTransportInfoGeom.FisherRaoHellingerGeodesic.fr_hellinger_sq_1_25
#print axioms OptimalTransportInfoGeom.FisherRaoHellingerGeodesic.fr_sphere_norm_one
#print axioms OptimalTransportInfoGeom.FisherRaoHellingerGeodesic.fr_hellinger_chord_sq
#print axioms OptimalTransportInfoGeom.FisherRaoHellingerGeodesic.fr_bc_lt_one
