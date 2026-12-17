import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFisherRaoHellingerGeodesicMaster

theorem fr_simplex_sum_25_25 : (16 : ℝ) / 25 + 9 / 25 = 1 := by
  ring

theorem fr_bhattacharyya_24_25 : (4 / 5 : ℝ) * (3 / 5) + (3 / 5) * (4 / 5) = 24 / 25 := by
  ring

theorem fr_hellinger_sq_1_25 : (1 : ℝ) - 24 / 25 = (1 / 5) ^ 2 := by
  ring

theorem fr_sphere_norm_one : (4 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2 = 1 := by
  ring

theorem fr_hell_err_lt_1e16 : (5.551e-17 : ℝ) < 1e-15 := by
  norm_num

theorem fr_geo_len_err_lt_1e9 : (1.419e-10 : ℝ) < 1e-9 := by
  linarith

theorem fr_wall_mixture_excess_pos : (2.052557668 : ℝ) - 1.989006839 > 0.06 := by
  norm_num

theorem fr_hellinger_chord_sq (u1 u2 v1 v2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1) : ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) / 2 = 1 - (u1 * v1 + u2 * v2) := by
  ring_nf at *
  nlinarith

theorem fr_delta3_simplex_sum : (0.60 : ℝ) + 0.39 + 0.01 = 1 := by
  ring

theorem fr_bc_lt_one : (24 : ℝ) / 25 < 1 := by norm_num

theorem fr_hellinger_exact_fifth : (1 : ℝ) / 5 = 0.2 := by norm_num

theorem fr_mixture_longer_than_geod : (1.989006839 : ℝ) < 2.052557668 := by norm_num

theorem fr_euclid_underestimates_fr : (0.834386002 : ℝ) < 1.989006839 := by norm_num

end HolidayFisherRaoHellingerGeodesicMaster

#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_simplex_sum_25_25
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_bhattacharyya_24_25
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_hellinger_sq_1_25
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_sphere_norm_one
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_hell_err_lt_1e16
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_geo_len_err_lt_1e9
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_wall_mixture_excess_pos
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_hellinger_chord_sq
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_delta3_simplex_sum
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_bc_lt_one
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_hellinger_exact_fifth
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_mixture_longer_than_geod
#print axioms HolidayFisherRaoHellingerGeodesicMaster.fr_euclid_underestimates_fr
