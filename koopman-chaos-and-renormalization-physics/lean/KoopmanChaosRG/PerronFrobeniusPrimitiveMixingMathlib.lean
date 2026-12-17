import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.PerronFrobeniusPrimitiveMixing

theorem pf_markov_row_sum_one : (1 / 2 : ℝ) + 1 / 2 + 0 = 1 := by
  ring

theorem pf_stationary_fixed_point : (1 / 2 : ℝ) * (1 / 3) + (1 / 2) * (1 / 3) = 1 / 3 := by
  ring

theorem pf_p2_min_entry_quarter : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by
  ring

theorem pf_wielandt_n3_exact_five : ((3 : ℝ) - 1) ^ 2 + 1 = 5 := by
  ring

theorem pf_wielandt_curve_hasDerivAt (n : ℝ) : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 + 1) (2 * (n - 1)) n := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem pf_wall_c3_tv_exact_two_thirds : (1 / 2 : ℝ) * ((2 / 3) + (1 / 3) + (1 / 3)) = 2 / 3 := by
  ring

theorem pf_spectral_gap_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  ring

theorem pf_wielandt_pos_for_all_n (n : ℝ) : 1 ≤ (n - 1) ^ 2 + 1 := by
  nlinarith [sq_nonneg (1 + (-1 : ℝ) * (n))]

theorem pf_trace_p_one : (1 / 2 : ℝ) + 0 + 1 / 2 = 1 := by
  ring

theorem pf_det_p_neg_quarter : (1 / 2 : ℝ) * (0 - 1 / 4) - (1 / 2) * (1 / 4 - 0) = -1 / 4 := by
  ring

theorem pf_wielandt_n4_exact_ten : ((4 : ℝ) - 1) ^ 2 + 1 = 10 := by
  norm_num

theorem pf_wall_c3_exceeds_half : (1 / 2 : ℝ) < 2 / 3 := by
  norm_num

theorem pf_p_eig_sum_trace : (1 : ℝ) + (1 / 2) + (-1 / 2) = 1 := by
  norm_num

end KoopmanChaosRG.PerronFrobeniusPrimitiveMixing

#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_markov_row_sum_one
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_stationary_fixed_point
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_p2_min_entry_quarter
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_wielandt_n3_exact_five
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_wielandt_curve_hasDerivAt
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_wall_c3_tv_exact_two_thirds
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_spectral_gap_half
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_wielandt_pos_for_all_n
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_trace_p_one
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_det_p_neg_quarter
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_wielandt_n4_exact_ten
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_wall_c3_exceeds_half
#print axioms KoopmanChaosRG.PerronFrobeniusPrimitiveMixing.pf_p_eig_sum_trace
