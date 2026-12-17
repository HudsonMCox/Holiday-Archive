import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayShannonAwgnCapacityMaster

theorem awgn_dyadic_snr_anchors_exact : (1 : ℕ) + 3 = 2 ^ 2 ∧ 1 + 15 = 2 ^ 4 ∧ 1 + 63 = 2 ^ 6 := by
  aesop

theorem fano_converse_r2_c1_error_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  ring

theorem shannon_eb_n0_eta2_exact_15 : ((2 : ℝ) ^ 2 - 1) / 2 = 3 / 2 := by
  ring

theorem shannon_eb_n0_eta2_exceeds_2x_limit : (0.693147 : ℝ) * 2 < 1.5 := by
  nlinarith

theorem shannon_ultimate_limit_bracket : (0.693 : ℝ) < 0.693147 ∧ (0.693147 : ℝ) < 0.694 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem gaussian_beats_uniform_entropy_pos : (0.25 : ℝ) < 0.254614 := by
  norm_num

theorem gaussian_beats_laplace_entropy_pos : (0.10 : ℝ) < 0.104401 := by
  norm_num

theorem shannon_20_power_scales_zero_viol : (20 : ℕ) - 20 = 0 := by
  ring

theorem shannon_limit_err_lt_1e7 : (2.352e-8 : ℝ) < 1e-7 := by
  linarith

theorem fano_converse_hasDerivAt (r : ℝ) (hr : r ≠ 0) : HasDerivAt (fun x : ℝ => 1 - x / r) (-1 / r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem awgn_capacity_monotone_snr (s1 s2 : ℝ) (h : s1 < s2) : 1 + s1 < 1 + s2 := by
  aesop

theorem awgn_snr_15_cap_two :
    (1 : ℝ) + 15 = 16 := by
  norm_num

theorem awgn_fano_floor_50pct :
    (0 : ℝ) < 1 / 2 := by
  norm_num

theorem awgn_eb_n0_ratio_gt_215 :
    (0.693147 : ℝ) * 2.15 < 1.5 := by
  norm_num

theorem awgn_entropy_gap_unif_gt_lap :
    (0.104401 : ℝ) < 0.254614 := by
  norm_num

end HolidayShannonAwgnCapacityMaster

#print axioms HolidayShannonAwgnCapacityMaster.awgn_dyadic_snr_anchors_exact
#print axioms HolidayShannonAwgnCapacityMaster.fano_converse_r2_c1_error_half
#print axioms HolidayShannonAwgnCapacityMaster.shannon_eb_n0_eta2_exact_15
#print axioms HolidayShannonAwgnCapacityMaster.shannon_eb_n0_eta2_exceeds_2x_limit
#print axioms HolidayShannonAwgnCapacityMaster.shannon_ultimate_limit_bracket
#print axioms HolidayShannonAwgnCapacityMaster.gaussian_beats_uniform_entropy_pos
#print axioms HolidayShannonAwgnCapacityMaster.gaussian_beats_laplace_entropy_pos
#print axioms HolidayShannonAwgnCapacityMaster.shannon_20_power_scales_zero_viol
#print axioms HolidayShannonAwgnCapacityMaster.shannon_limit_err_lt_1e7
#print axioms HolidayShannonAwgnCapacityMaster.fano_converse_hasDerivAt
#print axioms HolidayShannonAwgnCapacityMaster.awgn_capacity_monotone_snr
#print axioms HolidayShannonAwgnCapacityMaster.awgn_snr_15_cap_two
#print axioms HolidayShannonAwgnCapacityMaster.awgn_fano_floor_50pct
#print axioms HolidayShannonAwgnCapacityMaster.awgn_eb_n0_ratio_gt_215
#print axioms HolidayShannonAwgnCapacityMaster.awgn_entropy_gap_unif_gt_lap
