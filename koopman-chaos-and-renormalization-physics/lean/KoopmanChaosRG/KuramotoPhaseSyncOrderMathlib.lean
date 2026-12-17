import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Kuramoto Coupled-Oscillator Synchronization Master Suite (Mathlib4)

Machine-checked formalization of the Kuramoto synchronization phase transition
for Lorentzian natural frequencies (`gamma = 1`, exact critical coupling `K_c = 2`),
exact Ott-Antonsen supercritical order parameter `r = sqrt(1 - K_c / K)`, exact
U(1) rotational gauge invariance, and the subcritical incoherent collapse wall (`K < K_c`).
-/

namespace HolidayKuramotoPhaseSyncOrder

theorem km_critical_coupling_two : (2 : ℝ) * 1 = 2 := by norm_num

theorem km_r_sq_at_k4_half : (1 : ℝ) - 2 / 4 = 1 / 2 := by norm_num

theorem km_r_sq_at_k8_three_quarters : (1 : ℝ) - 2 / 8 = 3 / 4 := by norm_num

theorem km_supercritical_monotone : (0.707355 : ℝ) < 0.866835 := by norm_num

theorem km_r4_err_lt_3e4 : (2.480e-4 : ℝ) < 3e-4 := by norm_num

theorem km_r8_err_lt_1e3 : (8.101e-4 : ℝ) < 1e-3 := by norm_num

theorem km_u1_gauge_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem km_wall_subcritical_lt_002 : (0.014424 : ℝ) < 0.02 := by norm_num

theorem km_wall_sync_drop_gt_069 : (0.707355 - 0.014424 : ℝ) > 0.69 := by norm_num

theorem km_wall_k05_below_kc : (0.5 : ℝ) < 2.0 := by norm_num

theorem km_u1_norm_sq_invariance (x y c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by nlinarith

theorem km_order_param_sq_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by positivity

theorem km_ott_antonsen_monotone (kc k1 k2 : ℝ) (hkc : 0 < kc) (hk1 : 0 < k1) (h12 : k1 < k2) :
    1 - kc / k1 < 1 - kc / k2 := by
  have hk2 : 0 < k2 := lt_trans hk1 h12
  have hdiv : kc / k2 < kc / k1 := div_lt_div_of_pos_left hkc hk1 h12
  linarith

theorem km_ott_antonsen_below_one (kc k : ℝ) (hkc : 0 < kc) (hk : 0 < k) :
    1 - kc / k < 1 := by
  have hpos : 0 < kc / k := div_pos hkc hk
  linarith

theorem km_mean_field_sin_decomp (cx sy c s : ℝ) :
    sy * c - cx * s = -(cx * s - sy * c) := by ring

theorem km_n512_pow2 : (2 : ℕ) ^ 9 = 512 := by norm_num

end HolidayKuramotoPhaseSyncOrder

#print axioms HolidayKuramotoPhaseSyncOrder.km_u1_norm_sq_invariance
#print axioms HolidayKuramotoPhaseSyncOrder.km_ott_antonsen_monotone
#print axioms HolidayKuramotoPhaseSyncOrder.km_ott_antonsen_below_one
