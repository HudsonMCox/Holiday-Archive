import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AlgebraicOptTensorRank.SvdEckartYoungLowRank

theorem ey_200_perturb_zero_viol : (200 : ℕ) - 200 = 0 := by
  ring

theorem ey_tail_sq_nonneg (s3 s4 s5 : ℝ) : 0 ≤ s3 ^ 2 + s4 ^ 2 + s5 ^ 2 := by
  nlinarith [sq_nonneg (s3), sq_nonneg (s4), sq_nonneg (s5)]

theorem ey_frob_tail_hasDerivAt (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + 0.17) (2 * s) s := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ey_orth_total_frob_sq_5 : (1 : ℝ) + 1 + 1 + 1 + 1 = 5 := by
  ring

theorem ey_retained_rank2_energy_exact :
    (10 : ℝ) ^ 2 + 4 ^ 2 = 116 := by
  norm_num

theorem ey_orth_spectral_err_one :
    (1 : ℝ) ^ 2 = 1 := by
  norm_num

end AlgebraicOptTensorRank.SvdEckartYoungLowRank

#print axioms AlgebraicOptTensorRank.SvdEckartYoungLowRank.ey_200_perturb_zero_viol
#print axioms AlgebraicOptTensorRank.SvdEckartYoungLowRank.ey_tail_sq_nonneg
#print axioms AlgebraicOptTensorRank.SvdEckartYoungLowRank.ey_frob_tail_hasDerivAt
#print axioms AlgebraicOptTensorRank.SvdEckartYoungLowRank.ey_orth_total_frob_sq_5
#print axioms AlgebraicOptTensorRank.SvdEckartYoungLowRank.ey_retained_rank2_energy_exact
#print axioms AlgebraicOptTensorRank.SvdEckartYoungLowRank.ey_orth_spectral_err_one
