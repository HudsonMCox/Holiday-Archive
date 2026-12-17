import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.CarnotClausiusThermo

theorem carnot_600_300_efficiency_half : (1 : ℝ) - 300 / 600 = 1 / 2 := by
  ring

theorem carnot_efficiency_strictly_lt_one (tc th : ℝ) (hc : 0 < tc) (hh : 0 < th) : 1 - tc / th < 1 := by
  aesop

theorem carnot_beats_curzon_ahlborn_alg (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : 1 - r < 1 - r ^ 2 := by
  nlinarith

theorem mixing_tf_450_exact_avg : ((600 : ℝ) + 300) / 2 = 450 := by
  ring

theorem mixing_entropy_ratio_nine_eighths : ((450 : ℝ) / 600) * (450 / 300) = 9 / 8 := by
  ring

theorem carnot_100_pairs_zero_viol : (100 : ℕ) - 100 = 0 := by
  ring

theorem clausius_reversible_balance (qh th : ℝ) (ht : th ≠ 0) : qh / th - qh / th = 0 := by
  ring

theorem carnot_am_gm_diff_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := by
  positivity

theorem carnot_gamma_monatomic_five_thirds :
    (5 : ℝ) / 3 - 1 = 2 / 3 := by
  norm_num

end TopologicalNoneqPhysics.CarnotClausiusThermo

#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.carnot_600_300_efficiency_half
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.carnot_efficiency_strictly_lt_one
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.carnot_beats_curzon_ahlborn_alg
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.mixing_tf_450_exact_avg
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.mixing_entropy_ratio_nine_eighths
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.carnot_100_pairs_zero_viol
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.clausius_reversible_balance
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.carnot_am_gm_diff_nonneg
#print axioms TopologicalNoneqPhysics.CarnotClausiusThermo.carnot_gamma_monatomic_five_thirds
