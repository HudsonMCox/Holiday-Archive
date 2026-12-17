import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.KitaevMajoranaChain

theorem kitaev_bulk_dispersion_nonneg (t mu d c s : ℝ) : 0 ≤ (2 * t * c + mu) ^ 2 + (2 * d * s) ^ 2 := by
  nlinarith [sq_nonneg (1 - t), sq_nonneg (1 + t), sq_nonneg (1 - mu), sq_nonneg (1 + mu), sq_nonneg (1 - d), sq_nonneg (1 + d), sq_nonneg (1 - c), sq_nonneg (1 + c), sq_nonneg (1 - s), sq_nonneg (1 + s), sq_nonneg (t - mu), sq_nonneg (t + mu), sq_nonneg (t - d), sq_nonneg (t + d), sq_nonneg (t - c), sq_nonneg (t + c), sq_nonneg (t - s), sq_nonneg (t + s), sq_nonneg (mu - d), sq_nonneg (mu + d), sq_nonneg (mu - c), sq_nonneg (mu + c), sq_nonneg (mu - s), sq_nonneg (mu + s), sq_nonneg (d - c), sq_nonneg (d + c), sq_nonneg (d - s), sq_nonneg (d + s), sq_nonneg (c - s), sq_nonneg (c + s)]

theorem kitaev_sweet_spot_flat_band (t c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (2 * t * c) ^ 2 + (2 * t * s) ^ 2 = 4 * t ^ 2 := by
  linear_combination (4 * t ^ 2) * h

theorem kitaev_topological_pfaffian_sign_neg (t mu : ℝ) (h1 : -2 * t < mu) (h2 : mu < 2 * t) : (mu - 2 * t) * (mu + 2 * t) < 0 := by
  nlinarith

theorem kitaev_trivial_pfaffian_sign_pos (t mu : ℝ) (ht : 0 < t) (h : 2 * t < mu) : 0 < (mu - 2 * t) * (mu + 2 * t) := by
  nlinarith

theorem kitaev_critical_gap_closes_at_2t (t : ℝ) : (2 * t - 2 * t) ^ 2 + 0 ^ 2 = 0 := by
  ring

theorem majorana_fermion_count_conservation (L : ℕ) : 2 * L = 2 + 2 * (L - 1) ∨ L = 0 := by
  induction L with
    | zero => simp
    | succ k ih => simp [Finset.sum_range_succ, ih]; ring

theorem bdg_particle_hole_spectrum_sym (E : ℝ) : (-E) ^ 2 = E ^ 2 := by
  ring

theorem kitaev_trivial_gap_lower_bound (mu t : ℝ) (h : 2 * t < mu) : 0 < mu - 2 * t := by
  aesop

theorem majorana_clifford_sq_one_diff (g : ℝ) (h : g ^ 2 = 1) : g ^ 2 - 1 = 0 := by
  linear_combination h

theorem kitaev_sweet_spot_bulk_gap_exact :
    (2 * (1 : ℝ)) ^ 2 = 4 := by norm_num

theorem false_trivial_phase_topological_disproof :
    ¬ (((3 : ℝ) - 2) * (3 + 2) < 0) := by norm_num

end TopologicalNoneqPhysics.KitaevMajoranaChain

#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_bulk_dispersion_nonneg
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_sweet_spot_flat_band
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_topological_pfaffian_sign_neg
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_trivial_pfaffian_sign_pos
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_critical_gap_closes_at_2t
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.majorana_fermion_count_conservation
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.bdg_particle_hole_spectrum_sym
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_trivial_gap_lower_bound
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.majorana_clifford_sq_one_diff
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.kitaev_sweet_spot_bulk_gap_exact
#print axioms TopologicalNoneqPhysics.KitaevMajoranaChain.false_trivial_phase_topological_disproof
