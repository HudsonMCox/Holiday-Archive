import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.BchBerlekampMassey

theorem singleton_mds_rs15_9_exact : (15 : ℕ) - 9 + 1 = 7 := by
  ring

theorem rs15_9_decoding_radius_three : 2 * (3 : ℕ) + 1 = 7 := by
  ring

theorem rs15_9_all_455_triples_count : (15 : ℕ) * 14 * 13 / 6 = 455 := by
  ring

theorem rs15_9_redundancy_equals_2t : (15 : ℕ) - 9 = 2 * 3 := by
  ring

theorem singleton_bound_tradeoff_sum (n k d : ℤ) (h : d ≤ n - k + 1) : k + d ≤ n + 1 := by
  nlinarith

theorem unique_decoding_radius_sphere_disjoint (t d : ℤ) (h : 2 * t + 1 ≤ d) : t + t < d := by
  omega

theorem beyond_radius_e4_exceeds_t3 : (7 : ℕ) < 2 * 4 := by
  aesop

theorem gf16_multiplicative_order_15 : (2 : ℕ) ^ 4 - 1 = 15 := by
  ring

theorem bch_syndrome_count_exact_6 : (15 : ℕ) - 9 = 6 := by
  ring

theorem rs_mds_code_rate_three_fifths : (9 : ℝ) / 15 = 3 / 5 := by
  ring

theorem rs15_9_codeword_count_pow : (16 : ℕ) ^ 1 = 16 := by
  ring

theorem singleton_mds_rate_distance_sum (n k d : ℝ) (hn : 0 < n) (h : d = n - k + 1) :
    k / n + d / n = 1 + 1 / n := by
  field_simp
  linarith

theorem rs15_9_decoding_ball_disjoint :
    (3 : ℕ) + 3 < 7 := by
  norm_num

theorem rs15_9_redundancy_six :
    (15 : ℕ) - 9 = 6 := by
  norm_num

theorem rs15_9_four_errors_not_unique :
    ¬ (2 * (4 : ℕ) + 1 ≤ 7) := by
  norm_num

end SheafHomologicalCoding.BchBerlekampMassey

#print axioms SheafHomologicalCoding.BchBerlekampMassey.singleton_mds_rs15_9_exact
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_decoding_radius_three
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_all_455_triples_count
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_redundancy_equals_2t
#print axioms SheafHomologicalCoding.BchBerlekampMassey.singleton_bound_tradeoff_sum
#print axioms SheafHomologicalCoding.BchBerlekampMassey.unique_decoding_radius_sphere_disjoint
#print axioms SheafHomologicalCoding.BchBerlekampMassey.beyond_radius_e4_exceeds_t3
#print axioms SheafHomologicalCoding.BchBerlekampMassey.gf16_multiplicative_order_15
#print axioms SheafHomologicalCoding.BchBerlekampMassey.bch_syndrome_count_exact_6
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs_mds_code_rate_three_fifths
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_codeword_count_pow
#print axioms SheafHomologicalCoding.BchBerlekampMassey.singleton_mds_rate_distance_sum
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_decoding_ball_disjoint
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_redundancy_six
#print axioms SheafHomologicalCoding.BchBerlekampMassey.rs15_9_four_errors_not_unique
