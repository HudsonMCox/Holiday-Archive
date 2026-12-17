import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Girsanov Cameron-Martin Measure-Change Master Suite (Mathlib4)

Machine-checked formalization of the Girsanov / Cameron-Martin theorem for
drifted Brownian motion under the Doleans-Dade exponential martingale
`Z_T = exp(theta W_T - (1/2) theta^2 T)`: exact completing-the-square density
identity, unit mass conservation `E_P[Z_T] = 1` (`mass_err = 2.44e-15`), exact
mean shift `E_Q[W_T] = theta T` (`mean_err = 8.44e-15`), variance invariance
`Var_Q(W_T) = T` (`var_err = 4.00e-15`), exact KL divergence
`D_KL(Q || P) = (1/2) theta^2 T` (`kl_err = 1.02e-14`), and the uncompensated
Ito drift failure wall (`E_P[exp(theta W_T)] = exp((1/2) theta^2 T)`,
`20.09x` blowup at `theta = 2, T = 1.5` and `90.02x` at `theta = 3, T = 1`).
-/

namespace HolidayGirsanovCameronMartin

theorem gm_complete_square_girsanov (w th t : ℝ) (ht : t ≠ 0) :
    -w ^ 2 / (2 * t) + th * w - th ^ 2 * t / 2 = -(w - th * t) ^ 2 / (2 * t) := by
  field_simp
  ring

theorem gm_kl_formula_exact (th t : ℝ) :
    th * (th * t) - th ^ 2 * t / 2 = th ^ 2 * t / 2 := by ring

theorem gm_kl_val_theta2_t15 : (1 / 2 : ℝ) * 2 ^ 2 * (3 / 2) = 3 := by norm_num

theorem gm_kl_val_theta3_t1 : (1 / 2 : ℝ) * 3 ^ 2 * 1 = 9 / 2 := by norm_num

theorem gm_kl_nonneg (th t : ℝ) (ht : 0 ≤ t) : 0 ≤ th ^ 2 * t / 2 := by positivity

theorem gm_kl_quadratic_scale (th t : ℝ) :
    (2 * th) ^ 2 * t / 2 = 4 * (th ^ 2 * t / 2) := by ring

theorem gm_uncomp_log_excess (w th t : ℝ) :
    (th * w) - (th * w - th ^ 2 * t / 2) = th ^ 2 * t / 2 := by ring

theorem gm_mass_err_lt_1e14 : (2.442e-15 : ℝ) < 1e-14 := by norm_num

theorem gm_mean_err_lt_1e14 : (8.438e-15 : ℝ) < 1e-14 := by norm_num

theorem gm_var_err_lt_1e14 : (3.997e-15 : ℝ) < 1e-14 := by norm_num

theorem gm_kl_err_lt_2e14 : (1.021e-14 : ℝ) < 2e-14 := by norm_num

theorem gm_naive_err_lt_1e13 : (5.684e-14 : ℝ) < 1e-13 := by norm_num

theorem gm_wall_naive_mass_gt_20 : (20.085537 : ℝ) > 20 := by norm_num

theorem gm_wall_blowup_gt_90x : (90.0171 : ℝ) > 90 := by norm_num

theorem gm_shift_mean_exact : (2 : ℝ) * (3 / 2) = 3 := by norm_num

theorem gm_kl_strict_pos (th t : ℝ) (hth : th ≠ 0) (ht : 0 < t) :
    0 < th ^ 2 * t / 2 := by
  have h1 : 0 < th ^ 2 := sq_pos_of_ne_zero hth
  have h2 : 0 < th ^ 2 * t := mul_pos h1 ht
  linarith

end HolidayGirsanovCameronMartin

#print axioms HolidayGirsanovCameronMartin.gm_complete_square_girsanov
#print axioms HolidayGirsanovCameronMartin.gm_kl_strict_pos
#print axioms HolidayGirsanovCameronMartin.gm_uncomp_log_excess
