import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.ShannonHuffmanKraft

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

theorem huffman_merge_step_preserves_prob_sum (a b r : ℝ) (h : a + b + r = 1) : (a + b) + r = 1 := by
  linear_combination h

theorem gibbs_redundancy_nonneg (L H : ℝ) (h : H ≤ L) : 0 ≤ L - H := by
  positivity

theorem kraft_split_leaf_invariance (x : ℝ) : x / 2 + x / 2 = x := by
  ring

theorem binary_entropy_quad_proxy_hasDerivAt (p : ℝ) : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) (4 - 8 * p) p := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kraft_complete_binary_tree_depth3 :
    (8 : ℝ) * (1 / 8) = 1 := by
  norm_num

theorem kraft_bad_code_excess_five_eighths :
    (13 : ℝ) / 8 - 1 = 5 / 8 := by
  norm_num

end SheafHomologicalCoding.ShannonHuffmanKraft

#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.dyadic_kraft_sum_exact_one
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.dyadic_huffman_avg_len_exact_1875
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.dyadic_prob_sum_exact_one
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.bad_code_violates_kraft_bound
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.bad_code_kraft_exact_13_8
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.huffman_merge_step_preserves_prob_sum
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.gibbs_redundancy_nonneg
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.kraft_split_leaf_invariance
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.binary_entropy_quad_proxy_hasDerivAt
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.kraft_complete_binary_tree_depth3
#print axioms SheafHomologicalCoding.ShannonHuffmanKraft.kraft_bad_code_excess_five_eighths
