import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.BirkhoffErgodicMixing

theorem birkhoff_space_avg_exact_5_6 : (1 / 2 : ℝ) + 1 / 3 = 5 / 6 := by
  ring

theorem birkhoff_rational_wall_gap_one : (1 : ℝ) - 0 = 1 := by
  ring

theorem birkhoff_golden_quadratic_zero (p : ℝ) (hp : p ^ 2 + p = 1) : p ^ 2 = 1 - p := by
  linear_combination hp

theorem birkhoff_five_orbit_wraps : (5 : ℝ) * (1 / 5) = 1 := by
  ring

theorem birkhoff_ten_bins_sum_one : (10 : ℝ) * (1 / 10) = 1 := by
  ring

theorem birkhoff_observable_nonneg (c x : ℝ) : 0 ≤ c ^ 2 + x ^ 2 := by
  nlinarith [sq_nonneg (c), sq_nonneg (x)]

theorem birkhoff_x2_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem birkhoff_discrepancy_inv_n_pos (n : ℝ) (hn : 0 < n) :
    0 < 1 / n := by
  positivity

theorem birkhoff_golden_norm_eq_neg_one (a b : ℝ) (h : b ^ 2 = 5 * a ^ 2) :
    a ^ 2 - b ^ 2 = -4 * a ^ 2 := by
  linarith

end KoopmanChaosRG.BirkhoffErgodicMixing

#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_space_avg_exact_5_6
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_rational_wall_gap_one
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_golden_quadratic_zero
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_five_orbit_wraps
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_ten_bins_sum_one
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_observable_nonneg
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_x2_hasDerivAt
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_discrepancy_inv_n_pos
#print axioms KoopmanChaosRG.BirkhoffErgodicMixing.birkhoff_golden_norm_eq_neg_one
