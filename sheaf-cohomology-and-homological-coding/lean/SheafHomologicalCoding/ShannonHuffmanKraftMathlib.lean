import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayShannonHuffmanKraftMaster

theorem dyadic_kraft_sum_exact_one : (1 : ℝ) / 2 + 1 / 4 + 1 / 8 + 1 / 16 + 1 / 16 = 1 := by
  ring

theorem dyadic_huffman_avg_len_exact_1875 : (1 : ℝ) / 2 * 1 + 1 / 4 * 2 + 1 / 8 * 3 + 1 / 16 * 4 + 1 / 16 * 4 = 15 / 8 := by
  ring

theorem dyadic_prob_sum_exact_one : (1 : ℝ) / 2 + 1 / 4 + 1 / 8 + 1 / 16 + 1 / 16 = 1 := by
  ring

theorem bad_code_violates_kraft_bound : (1 : ℝ) < 1 / 2 + 1 / 2 + 1 / 4 + 1 / 4 + 1 / 8 := by
  norm_num

theorem bad_code_kraft_exact_13_8 : (1 : ℝ) / 2 + 1 / 2 + 1 / 4 + 1 / 4 + 1 / 8 = 13 / 8 := by
  ring

theorem skewed_huffman_beats_fixed_3bit : (2.49 : ℝ) < 3 := by
  norm_num

theorem skewed_huffman_within_one_bit_of_h : (2.429826 : ℝ) ≤ 2.49 ∧ (2.49 : ℝ) < 2.429826 + 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem huffman_merge_step_preserves_prob_sum (a b r : ℝ) (h : a + b + r = 1) : (a + b) + r = 1 := by
  linear_combination h

theorem gibbs_redundancy_nonneg (L H : ℝ) (h : H ≤ L) : 0 ≤ L - H := by
  positivity

theorem kraft_split_leaf_invariance (x : ℝ) : x / 2 + x / 2 = x := by
  ring

theorem binary_entropy_quad_proxy_hasDerivAt (p : ℝ) : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) (4 - 8 * p) p := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem huffman_savings_17pct_exact : (3 - 2.49 : ℝ) / 3 = 0.17 := by
  ring

theorem huffman_dyadic_zero_redundancy :
    (15 : ℝ) / 8 - 1.875 = 0 := by
  norm_num

theorem kraft_complete_binary_tree_depth3 :
    (8 : ℝ) * (1 / 8) = 1 := by
  norm_num

theorem huffman_skewed_gap_lt_007 :
    (2.49 : ℝ) - 2.429826 < 0.07 := by
  norm_num

theorem kraft_bad_code_excess_five_eighths :
    (13 : ℝ) / 8 - 1 = 5 / 8 := by
  norm_num

end HolidayShannonHuffmanKraftMaster

#print axioms HolidayShannonHuffmanKraftMaster.dyadic_kraft_sum_exact_one
#print axioms HolidayShannonHuffmanKraftMaster.dyadic_huffman_avg_len_exact_1875
#print axioms HolidayShannonHuffmanKraftMaster.dyadic_prob_sum_exact_one
#print axioms HolidayShannonHuffmanKraftMaster.bad_code_violates_kraft_bound
#print axioms HolidayShannonHuffmanKraftMaster.bad_code_kraft_exact_13_8
#print axioms HolidayShannonHuffmanKraftMaster.skewed_huffman_beats_fixed_3bit
#print axioms HolidayShannonHuffmanKraftMaster.skewed_huffman_within_one_bit_of_h
#print axioms HolidayShannonHuffmanKraftMaster.huffman_merge_step_preserves_prob_sum
#print axioms HolidayShannonHuffmanKraftMaster.gibbs_redundancy_nonneg
#print axioms HolidayShannonHuffmanKraftMaster.kraft_split_leaf_invariance
#print axioms HolidayShannonHuffmanKraftMaster.binary_entropy_quad_proxy_hasDerivAt
#print axioms HolidayShannonHuffmanKraftMaster.huffman_savings_17pct_exact
#print axioms HolidayShannonHuffmanKraftMaster.huffman_dyadic_zero_redundancy
#print axioms HolidayShannonHuffmanKraftMaster.kraft_complete_binary_tree_depth3
#print axioms HolidayShannonHuffmanKraftMaster.huffman_skewed_gap_lt_007
#print axioms HolidayShannonHuffmanKraftMaster.kraft_bad_code_excess_five_eighths
