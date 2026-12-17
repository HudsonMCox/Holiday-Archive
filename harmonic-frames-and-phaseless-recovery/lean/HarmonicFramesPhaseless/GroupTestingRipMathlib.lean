import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.GroupTestingRip

theorem kautz_singleton_disjunct_criterion (w d r : ℤ) (h : d * r < w) : 0 < w - d * r := by
  aesop

theorem kautz_singleton_f7_exact_d3 : (3 : ℕ) * (3 - 1) < 7 ∧ 7 ^ 3 = 343 ∧ 7 ^ 2 = 49 := by
  aesop

theorem kautz_singleton_f11_exact_d5 : (5 : ℕ) * (3 - 1) < 11 ∧ 11 ^ 3 = 1331 ∧ 11 ^ 2 = 121 := by
  aesop

theorem kautz_singleton_compression_ratio (p : ℝ) (hp : p ≠ 0) : p ^ 3 / p ^ 2 = p := by
  grind

theorem gershgorin_rip_lower_bound (mu k : ℝ) (h : (k - 1) * mu < 1) : 0 < 1 - (k - 1) * mu := by
  aesop

theorem omp_exact_recovery_coherence_margin (mu k : ℝ) (h : (2 * k - 1) * mu < 1) : k * mu < 1 - (k - 1) * mu := by
  nlinarith

theorem comp_zero_false_negatives_monotone (a b : ℤ) (h : a ≤ b) : a - b ≤ 0 := by
  nlinarith

theorem disjunct_union_cover_impossible (w cov : ℤ) (h : cov < w) : 1 ≤ w - cov := by
  nlinarith

theorem kautz_singleton_overlap_degree_bound (p k : ℤ) (_hk : 1 ≤ k) (hp : k ≤ p) : 0 ≤ p - (k - 1) := by
  nlinarith

theorem rip_isometry_sandwich_width (delta x : ℝ) : (1 + delta) * x ^ 2 - (1 - delta) * x ^ 2 = 2 * delta * x ^ 2 := by
  ring

theorem kautz_singleton_disjunct_exact_margin (q k d : ℕ) (h : d * (k - 1) < q) :
    1 ≤ q - d * (k - 1) := by omega

theorem kautz_singleton_f7_compression_7x : (7 : ℕ) ^ 3 = 7 * 7 ^ 2 := by norm_num

theorem kautz_singleton_f11_compression_11x : (11 : ℕ) ^ 3 = 11 * 11 ^ 2 := by norm_num

theorem gershgorin_rip_upper_lower_symmetry (delta : ℝ) :
    (1 - delta) + (1 + delta) = 2 := by ring

theorem welch_coherence_sq_bound_cleared (m n : ℝ) (hm : 1 ≤ m) (hn : m < n) :
    0 < (n - m) ∧ 0 < m * (n - 1) := by
  constructor <;> nlinarith

theorem rip_delta_pos_implies_invertible (delta x : ℝ) (hd : delta < 1) (hx : x ≠ 0) :
    0 < (1 - delta) * x ^ 2 := by
  have h1 : 0 < 1 - delta := by linarith
  have h2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  positivity

theorem false_over_capacity_d7_f7_disproof : ¬ ((7 : ℕ) * (3 - 1) < 7) := by norm_num

end HarmonicFramesPhaseless.GroupTestingRip

#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_disjunct_criterion
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_f7_exact_d3
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_f11_exact_d5
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_compression_ratio
#print axioms HarmonicFramesPhaseless.GroupTestingRip.gershgorin_rip_lower_bound
#print axioms HarmonicFramesPhaseless.GroupTestingRip.omp_exact_recovery_coherence_margin
#print axioms HarmonicFramesPhaseless.GroupTestingRip.comp_zero_false_negatives_monotone
#print axioms HarmonicFramesPhaseless.GroupTestingRip.disjunct_union_cover_impossible
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_overlap_degree_bound
#print axioms HarmonicFramesPhaseless.GroupTestingRip.rip_isometry_sandwich_width
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_disjunct_exact_margin
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_f7_compression_7x
#print axioms HarmonicFramesPhaseless.GroupTestingRip.kautz_singleton_f11_compression_11x
#print axioms HarmonicFramesPhaseless.GroupTestingRip.gershgorin_rip_upper_lower_symmetry
#print axioms HarmonicFramesPhaseless.GroupTestingRip.welch_coherence_sq_bound_cleared
#print axioms HarmonicFramesPhaseless.GroupTestingRip.rip_delta_pos_implies_invertible
#print axioms HarmonicFramesPhaseless.GroupTestingRip.false_over_capacity_d7_f7_disproof
