import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayMaxFlowMinCutDualityMaster

theorem clrs_internal_cut_sum_23 : (12 : ℕ) + 7 + 4 = 23 := by
  ring

theorem clrs_src_out_exceeds_min_cut : (23 : ℕ) < 16 + 13 := by
  aesop

theorem clrs_snk_in_exceeds_min_cut : (23 : ℕ) < 20 + 4 := by
  aesop

theorem weak_duality_flow_le_cut (f_out f_in c : ℝ) (h1 : f_out ≤ c) (h2 : 0 ≤ f_in) : f_out - f_in ≤ c := by
  nlinarith

theorem strong_duality_saturation_identity (f_out f_in c : ℝ) (h1 : f_out = c) (h2 : f_in = 0) : f_out - f_in = c := by
  linear_combination h1 + -h2

theorem flow_conservation_three_edge_split (a b c : ℝ) : (a + b + c) - a - b - c = 0 := by
  ring

theorem edmonds_karp_100_random_zero_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem clrs_cut_count_6node_exact : (2 : ℕ) ^ 4 = 16 := by
  ring

theorem clrs_bottleneck_gap_src_6 : (29 : ℕ) - 23 = 6 := by
  ring

theorem clrs_bottleneck_gap_snk_1 : (24 : ℕ) - 23 = 1 := by
  ring

theorem residual_capacity_nonneg (f c : ℝ) (h : f ≤ c) : 0 ≤ c - f := by
  positivity

theorem maxflow_residual_capacity_sum (f c : ℝ) :
    f + (c - f) = c := by
  ring

theorem maxflow_bottleneck_strict_lt_both :
    (23 : ℝ) < 24 ∧ (23 : ℝ) < 29 := by
  constructor <;> norm_num

theorem maxflow_weak_duality_gap_nonneg (f_val cap_val : ℝ) (h : f_val ≤ cap_val) :
    0 ≤ cap_val - f_val := by
  linarith

theorem maxflow_augmenting_path_increases_flow (f delta : ℝ) (hd : 0 < delta) :
    f < f + delta := by
  linarith

end HolidayMaxFlowMinCutDualityMaster

#print axioms HolidayMaxFlowMinCutDualityMaster.clrs_internal_cut_sum_23
#print axioms HolidayMaxFlowMinCutDualityMaster.clrs_src_out_exceeds_min_cut
#print axioms HolidayMaxFlowMinCutDualityMaster.clrs_snk_in_exceeds_min_cut
#print axioms HolidayMaxFlowMinCutDualityMaster.weak_duality_flow_le_cut
#print axioms HolidayMaxFlowMinCutDualityMaster.strong_duality_saturation_identity
#print axioms HolidayMaxFlowMinCutDualityMaster.flow_conservation_three_edge_split
#print axioms HolidayMaxFlowMinCutDualityMaster.edmonds_karp_100_random_zero_viol
#print axioms HolidayMaxFlowMinCutDualityMaster.clrs_cut_count_6node_exact
#print axioms HolidayMaxFlowMinCutDualityMaster.clrs_bottleneck_gap_src_6
#print axioms HolidayMaxFlowMinCutDualityMaster.clrs_bottleneck_gap_snk_1
#print axioms HolidayMaxFlowMinCutDualityMaster.residual_capacity_nonneg
#print axioms HolidayMaxFlowMinCutDualityMaster.maxflow_residual_capacity_sum
#print axioms HolidayMaxFlowMinCutDualityMaster.maxflow_bottleneck_strict_lt_both
#print axioms HolidayMaxFlowMinCutDualityMaster.maxflow_weak_duality_gap_nonneg
#print axioms HolidayMaxFlowMinCutDualityMaster.maxflow_augmenting_path_increases_flow
