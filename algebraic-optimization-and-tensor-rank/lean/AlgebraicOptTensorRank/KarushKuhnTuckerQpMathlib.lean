import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.KarushKuhnTuckerQp

theorem kkt_stationarity_at_2_1 : 2 * ((2 : ℝ) - 3) + 2 = 0 ∧ 2 * ((1 : ℝ) - 2) + 2 = 0 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem kkt_complementary_slackness_zero : (2 : ℝ) * (2 + 1 - 3) = 0 := by
  ring

theorem kkt_strong_duality_exact_two : ((2 : ℝ) - 3) ^ 2 + (1 - 2) ^ 2 = 2 ∧ -(1 / 2 : ℝ) * 2 ^ 2 + 2 * 2 = 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem kkt_dual_concavity_hasDerivAt (l : ℝ) : HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ 2 + 2 * t) (-l + 2) l := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kkt_nonconvex_trap_grad_zero : (-2 : ℝ) * 0 = 0 := by
  ring

theorem kkt_nonconvex_trap_strictly_subopt : -(1 : ℝ) ^ 2 < -(0 : ℝ) ^ 2 := by
  aesop

theorem kkt_nonconvex_trap_gap_one : (0 : ℝ) - (-1) = 1 := by
  ring

theorem kkt_unconstrained_infeasible : (3 : ℝ) < 3 + 2 := by
  aesop

theorem kkt_nonconvex_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * x) x := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kkt_weak_duality_gap_nonneg (x y l : ℝ) (h : x + y ≤ 3) (hl : 0 ≤ l) :
    -(1 / 2 : ℝ) * l ^ 2 + 2 * l ≤ (x - 3) ^ 2 + (y - 2) ^ 2 := by
  have h1 : (x - 3) ^ 2 + (y - 2) ^ 2 + l * (x + y - 3) =
      (x - 3 + l / 2) ^ 2 + (y - 2 + l / 2) ^ 2 + (-(1 / 2) * l ^ 2 + 2 * l) := by ring
  nlinarith [sq_nonneg (x - 3 + l / 2), sq_nonneg (y - 2 + l / 2)]

theorem kkt_primal_value_two :
    ((2 : ℝ) - 3) ^ 2 + (1 - 2) ^ 2 = 2 := by
  norm_num

theorem kkt_inactive_multipliers_zero :
    (0 : ℝ) * (-2) = 0 ∧ (0 : ℝ) * (-1) = 0 := by
  constructor <;> norm_num

theorem kkt_nonconvex_endpoints_tie :
    -(1 : ℝ) ^ 2 = -(-1 : ℝ) ^ 2 := by
  norm_num

end AlgebraicOptTensorRank.KarushKuhnTuckerQp

#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_stationarity_at_2_1
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_complementary_slackness_zero
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_strong_duality_exact_two
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_dual_concavity_hasDerivAt
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_nonconvex_trap_grad_zero
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_nonconvex_trap_strictly_subopt
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_nonconvex_trap_gap_one
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_unconstrained_infeasible
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_nonconvex_hasDerivAt
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_weak_duality_gap_nonneg
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_primal_value_two
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_inactive_multipliers_zero
#print axioms AlgebraicOptTensorRank.KarushKuhnTuckerQp.kkt_nonconvex_endpoints_tie
