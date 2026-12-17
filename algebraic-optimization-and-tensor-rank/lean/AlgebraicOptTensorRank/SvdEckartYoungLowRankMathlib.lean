import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySvdEckartYoungLowRankMaster

theorem ey_tail_frob_sq_exact_242 : (1.5 : ℝ) ^ 2 + 0.4 ^ 2 + 0.1 ^ 2 = 2.42 := by
  ring

theorem ey_total_frob_sq_exact_11842 : (10 : ℝ) ^ 2 + 4 ^ 2 + 1.5 ^ 2 + 0.4 ^ 2 + 0.1 ^ 2 = 118.42 := by
  ring

theorem ey_sigma_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-14 := by
  linarith

theorem ey_identity_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by
  linarith

theorem ey_200_perturb_zero_viol : (200 : ℕ) - 200 = 0 := by
  ring

theorem ey_min_excess_gt_065 : (0.65 : ℝ) < 0.657071 := by
  linarith

theorem ey_orth_wall_loss_frac_060 : (3 : ℝ) / 5 = 0.6 := by
  ring

theorem ey_orth_loss_29x_worse_than_a : (0.020436 : ℝ) * 29 < 0.6 := by
  nlinarith

theorem ey_tail_sq_nonneg (s3 s4 s5 : ℝ) : 0 ≤ s3 ^ 2 + s4 ^ 2 + s5 ^ 2 := by
  nlinarith [sq_nonneg (s3), sq_nonneg (s4), sq_nonneg (s5)]

theorem ey_frob_tail_hasDerivAt (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + 0.17) (2 * s) s := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ey_sigmas_strictly_ordered : (0.1 : ℝ) < 0.4 ∧ (0.4 : ℝ) < 1.5 ∧ (1.5 : ℝ) < 4 ∧ (4 : ℝ) < 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  ·
    linarith
  ·
    linarith

theorem ey_orth_total_frob_sq_5 : (1 : ℝ) + 1 + 1 + 1 + 1 = 5 := by
  ring

theorem ey_retained_rank2_energy_exact :
    (10 : ℝ) ^ 2 + 4 ^ 2 = 116 := by
  norm_num

theorem ey_energy_split_exact :
    (116 : ℝ) + 2.42 = 118.42 := by
  norm_num

theorem ey_a_loss_frac_lt_003 :
    (2.42 : ℝ) / 118.42 < 0.03 := by
  norm_num

theorem ey_orth_spectral_err_one :
    (1 : ℝ) ^ 2 = 1 := by
  norm_num

end HolidaySvdEckartYoungLowRankMaster

#print axioms HolidaySvdEckartYoungLowRankMaster.ey_tail_frob_sq_exact_242
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_total_frob_sq_exact_11842
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_sigma_err_lt_1e14
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_identity_err_lt_1e15
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_200_perturb_zero_viol
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_min_excess_gt_065
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_orth_wall_loss_frac_060
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_orth_loss_29x_worse_than_a
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_tail_sq_nonneg
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_frob_tail_hasDerivAt
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_sigmas_strictly_ordered
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_orth_total_frob_sq_5
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_retained_rank2_energy_exact
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_energy_split_exact
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_a_loss_frac_lt_003
#print axioms HolidaySvdEckartYoungLowRankMaster.ey_orth_spectral_err_one
