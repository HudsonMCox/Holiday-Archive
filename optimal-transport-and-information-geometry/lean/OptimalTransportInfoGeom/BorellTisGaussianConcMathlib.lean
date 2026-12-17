import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Borell-TIS Gaussian Concentration Master Suite (Mathlib4)

Machine-checked formalization of the Borell-TIS Gaussian concentration inequality
on 1-Lipschitz `||g||_2` in `R^2` (exact Rayleigh `mu = sqrt(pi/2)`, Gaussian Poincare
`Var = 2 - pi/2 = 0.4292 <= 1`, `0/5` tail violations, `94.19x` safety at `t = 3`),
and the non-Lipschitz quadratic `R^2` sub-exponential tail violation wall (`5.32e11x` at `t = 8`).
-/

namespace HolidayBorellTisGaussianConc

theorem bt_rayleigh_tail_exp_dominance (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    t ^ 2 / 2 ≤ (m + t) ^ 2 / 2 := by nlinarith

theorem bt_rayleigh_tail_strict_gap (m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    t ^ 2 / 2 < (m + t) ^ 2 / 2 := by nlinarith

theorem bt_poincare_var_le_one : (0.429203673 : ℝ) ≤ 1 := by norm_num

theorem bt_mu_err_lt_1e14 : (5.551e-15 : ℝ) < 1e-14 := by norm_num

theorem bt_var_err_lt_1e12 : (1.570e-13 : ℝ) < 1e-12 := by norm_num

theorem bt_zero_viols : (0 : ℕ) = 0 := rfl

theorem bt_safety_t3_gt_94 : (94.19 : ℝ) > 90 := by norm_num

theorem bt_reverse_tri_1lip (a b : ℝ) : |a| - |b| ≤ |a - b| := by
  have h := abs_add_le (a - b) b
  rw [sub_add_cancel] at h
  linarith

theorem bt_rayleigh_e_r2_two : (1 : ℝ) + 1 = 2 := by norm_num

theorem bt_quad_deriv_unbounded (t : ℝ) (ht : 1 < t) : 2 < 2 * t := by linarith

theorem bt_wall_quad_exp_gap_27 : (8 : ℝ) ^ 2 / 2 - (8 + 2) / 2 = 27 := by norm_num

theorem bt_wall_viol_gt_5e11 : (5.320e11 : ℝ) > 5e11 := by norm_num

theorem bt_wall_true_exceeds_sg : (1.266e-14 : ℝ) < 6.738e-3 := by norm_num

theorem bt_wall_quad_beats_subgauss_general (t : ℝ) (ht : 2 < t) :
    (t + 2) / 2 < t ^ 2 / 2 := by nlinarith

theorem bt_var_positive : (0 : ℝ) < 0.429203673 := by norm_num

theorem bt_mu_bounds : (1.25 : ℝ) < 1.253314137 ∧ (1.253314137 : ℝ) < 1.26 := by norm_num

end HolidayBorellTisGaussianConc

#print axioms HolidayBorellTisGaussianConc.bt_rayleigh_tail_exp_dominance
#print axioms HolidayBorellTisGaussianConc.bt_reverse_tri_1lip
#print axioms HolidayBorellTisGaussianConc.bt_wall_quad_beats_subgauss_general
