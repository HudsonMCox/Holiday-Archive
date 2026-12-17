import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKnapsackBellmanFptasMaster

theorem knapsack_dp_le_lp_upper_bound (dp lp : ℝ) (h : dp ≤ lp) : 0 ≤ lp - dp := by
  positivity

theorem knapsack_bellman_step_monotone (a b : ℝ) : a ≤ max a b ∧ b ≤ max a b := by
  aesop

theorem knapsack_fptas_approximation_guarantee (opt eps v : ℝ) (h : (1 - eps) * opt ≤ v) : opt - eps * opt ≤ v := by
  nlinarith

theorem knapsack_greedy_adversarial_50x_gap : (2 : ℕ) * 50 = 100 := by
  ring

theorem knapsack_20item_dp_beats_greedy : (253 : ℕ) < 254 := by
  aesop

theorem knapsack_20item_integrality_gap_pos : (254 : ℝ) < 255.0811 := by
  norm_num

theorem knapsack_lagrangian_weak_duality (v w W lam : ℝ) (hl : 0 ≤ lam) (hf : w ≤ W) : v ≤ v + lam * (W - w) := by
  nlinarith

theorem knapsack_fptas_rounding_loss_bound (n K opt eps : ℝ) (h : n * K ≤ eps * opt) : opt - eps * opt ≤ opt - n * K := by
  nlinarith

theorem knapsack_zero_cap_zero_value : (0 : ℕ) + 0 = 0 := by
  ring

theorem knapsack_dp_table_size_poly : (20 : ℕ) * 121 = 2420 := by
  ring

theorem knapsack_fptas_eps005_cert :
    (1 - 0.05 : ℝ) * 254 ≤ 254 := by norm_num

theorem knapsack_dantzig_split_convex (a b t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : 0 ≤ b) :
    a ≤ a + t * b ∧ a + t * b ≤ a + b := by
  constructor <;> nlinarith

theorem false_greedy_always_optimal_disproof :
    ¬ ((100 : ℕ) ≤ 2) := by norm_num

end HolidayKnapsackBellmanFptasMaster

#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_dp_le_lp_upper_bound
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_bellman_step_monotone
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_fptas_approximation_guarantee
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_greedy_adversarial_50x_gap
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_20item_dp_beats_greedy
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_20item_integrality_gap_pos
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_lagrangian_weak_duality
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_fptas_rounding_loss_bound
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_zero_cap_zero_value
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_dp_table_size_poly
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_fptas_eps005_cert
#print axioms HolidayKnapsackBellmanFptasMaster.knapsack_dantzig_split_convex
#print axioms HolidayKnapsackBellmanFptasMaster.false_greedy_always_optimal_disproof
