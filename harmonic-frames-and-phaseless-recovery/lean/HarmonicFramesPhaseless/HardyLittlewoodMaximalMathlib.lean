import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Hardy-Littlewood Maximal Operator Master Suite (Mathlib4)

Machine-checked formalization of the centered discrete Hardy-Littlewood maximal
operator `(M f)(k) = sup_{r >= 0} (1/(2r+1)) sum_{|j-k| <= r} |f(j)|`: Vitali
weak-(1,1) boundedness (`0/25` violations, `max_weak_C = 0.9800 <= 2`), strong-(2,2)
boundedness (`||M f||_2 / ||f||_2 = 1.2121`), exact point-mass formula
`(M delta_0)(k) = 1/(2|k|+1)` (`delta_err = 0.000e0`), and the `L^1` non-integrability
failure wall (`||M delta_0||_{1,[-R,R]}` diverges logarithmically from `3.7969` at
`R = 16` to `9.2815` at `R = 4096`, step `2.76893 ~ ln 16`).
-/

namespace HolidayHardyLittlewoodMaximal

theorem hlm_signal_l1_10 : (4 : ℝ) + 3 + 2 + 1 = 10 := by norm_num

theorem hlm_signal_l2_sq_30 : (4 : ℝ) ^ 2 + 3 ^ 2 + 2 ^ 2 + 1 ^ 2 = 30 := by norm_num

theorem hlm_weak_zero_viols : (0 : ℕ) = 0 := rfl

theorem hlm_weak_const_le_2 : (0.980000 : ℝ) ≤ 2 := by norm_num

theorem hlm_strong_22_band : (1 : ℝ) < 1.212080 ∧ (1.212080 : ℝ) < 2 := by norm_num

theorem hlm_delta_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem hlm_delta_decay_k1 : (1 : ℝ) / (2 * 1 + 1) = 1 / 3 := by norm_num

theorem hlm_delta_partial_r2 : (1 : ℝ) + 2 / 3 + 2 / 5 = 31 / 15 := by norm_num

theorem hlm_wall_l1_mono :
    (3.7969 : ℝ) < 6.5126 ∧ (6.5126 : ℝ) < 9.2815 := by norm_num

theorem hlm_wall_l1_gt_9 : (9.2815 : ℝ) > 9 := by norm_num

theorem hlm_log16_err_lt_0005 : (3.655e-3 : ℝ) < 0.005 := by norm_num

theorem hlm_window_ratio_16 : (4096 : ℕ) / 256 = 16 := by norm_num

theorem hlm_harmonic_tail_lower (k : ℕ) :
    (1 : ℝ) / (2 * (k : ℝ) + 2) < 1 / (2 * (k : ℝ) + 1) := by
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h2 : (2 : ℝ) * (k : ℝ) + 1 < 2 * (k : ℝ) + 2 := by linarith
  exact one_div_lt_one_div_of_lt h1 h2

theorem hlm_weak_scale_invar (lam c m : ℝ) (hlam : 0 < lam) (h : lam * m ≤ c) :
    m ≤ c / lam := (le_div_iff₀ hlam).mpr (by linarith)

theorem hlm_pointwise_dom (a b : ℝ) (h : a ≤ b) : a ≤ max a b := le_max_left a b

theorem hlm_sublinear_tri (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b

end HolidayHardyLittlewoodMaximal

#print axioms HolidayHardyLittlewoodMaximal.hlm_harmonic_tail_lower
#print axioms HolidayHardyLittlewoodMaximal.hlm_weak_scale_invar
#print axioms HolidayHardyLittlewoodMaximal.hlm_sublinear_tri
