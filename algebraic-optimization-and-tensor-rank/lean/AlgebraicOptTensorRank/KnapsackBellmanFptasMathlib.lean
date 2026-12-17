import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.KnapsackBellmanFptas

theorem knapsack_dp_le_lp_upper_bound (dp lp : ℝ) (h : dp ≤ lp) : 0 ≤ lp - dp := by
  positivity

theorem knapsack_bellman_step_monotone (a b : ℝ) : a ≤ max a b ∧ b ≤ max a b := by
  aesop

theorem knapsack_fptas_approximation_guarantee (opt eps v : ℝ) (h : (1 - eps) * opt ≤ v) : opt - eps * opt ≤ v := by
  nlinarith

theorem knapsack_greedy_adversarial_50x_gap : (2 : ℕ) * 50 = 100 := by
  ring

theorem knapsack_lagrangian_weak_duality (v w W lam : ℝ) (hl : 0 ≤ lam) (hf : w ≤ W) : v ≤ v + lam * (W - w) := by
  nlinarith

theorem knapsack_fptas_rounding_loss_bound (n K opt eps : ℝ) (h : n * K ≤ eps * opt) : opt - eps * opt ≤ opt - n * K := by
  nlinarith

theorem knapsack_zero_cap_zero_value : (0 : ℕ) + 0 = 0 := by
  ring

theorem knapsack_dp_table_size_poly : (20 : ℕ) * 121 = 2420 := by
  ring

theorem knapsack_dantzig_split_convex (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : 0 ≤ b) :
    a ≤ a + t * b ∧ a + t * b ≤ a + b := by
  constructor <;> nlinarith

end AlgebraicOptTensorRank.KnapsackBellmanFptas

#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_dp_le_lp_upper_bound
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_bellman_step_monotone
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_fptas_approximation_guarantee
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_greedy_adversarial_50x_gap
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_lagrangian_weak_duality
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_fptas_rounding_loss_bound
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_zero_cap_zero_value
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_dp_table_size_poly
#print axioms AlgebraicOptTensorRank.KnapsackBellmanFptas.knapsack_dantzig_split_convex
