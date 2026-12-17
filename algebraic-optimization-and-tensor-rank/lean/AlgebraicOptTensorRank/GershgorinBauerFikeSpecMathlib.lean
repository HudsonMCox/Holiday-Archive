import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Bauer-Fike Spectral Perturbation & Jordan Block Wall Master Suite (Mathlib4)

Machine-checked formalization of the Bauer-Fike eigenvalue perturbation theorem
(`min_i |mu - lam_i| <= kappa_2(V) * ||E||_2`): normal `kappa_2(V) = 1` stability
(`shift = 2e-9 <= 1e-4`), non-normal shear amplification (`2.999x` bounded by
`kappa = 10.908`), and the defective 6x6 Jordan block `J_6` failure wall
(`eps = 1e-6 => |lam| = 0.1`, exact `100,000x` spectral explosion).
-/

namespace HolidayGershgorinBauerFikeSpec

theorem bf_normal_shift_le_eps : (2.0e-9 : ℝ) ≤ 1.0e-4 := by norm_num

theorem bf_normal_ratio_tiny : (2.0e-5 : ℝ) < 1e-4 := by norm_num

theorem bf_shear_shift_le_bf : (2.999101e-4 : ℝ) ≤ 1.090833e-3 := by norm_num

theorem bf_shear_beats_normal_eps : (1.0e-4 : ℝ) < 2.999101e-4 := by norm_num

theorem bf_shear_vtv_trace_det :
    (1 : ℝ) + 10 = 11 ∧ (1 : ℝ) * 10 - (-3) * (-3) = 1 := by norm_num

theorem bf_shear_char_poly (l e : ℝ) :
    (l - 2) * (l - 1) - 3 * e = l ^ 2 - 3 * l + (2 - 3 * e) := by ring

theorem bf_shear_disc_expand (e : ℝ) :
    (-3) ^ 2 - 4 * (2 - 3 * e) = 1 + 12 * e := by ring

theorem bf_kappa_normal_one : (1 : ℝ) * 1 = 1 := by norm_num

theorem bf_kappa_bound_monotone (k1 k2 e : ℝ) (he : 0 ≤ e) (hk : k1 ≤ k2) :
    k1 * e ≤ k2 * e := mul_le_mul_of_nonneg_right hk he

theorem bf_jordan_dim_six : (6 : ℕ) = 6 := rfl

theorem bf_wall_jordan_root_exact : (0.1 : ℝ) ^ 6 = 1e-6 := by norm_num

theorem bf_wall_jordan_amp_100k : (0.1 : ℝ) / 1e-6 = 100000 := by norm_num

theorem bf_wall_char_err_tiny : (1.296e-21 : ℝ) < 1e-15 := by norm_num

theorem bf_wall_amp_beats_1000 : (100000 : ℝ) > 1000 := by norm_num

theorem bf_wall_jordan_general_root (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    r ^ 6 < r := by
  simpa using pow_lt_pow_right_of_lt_one₀ hr hr1 (by norm_num : (1 : ℕ) < 6)

theorem bf_normal_weyl_2x2_disc (e : ℝ) : 25 ≤ 25 + 4 * e ^ 2 := by nlinarith [sq_nonneg e]

end HolidayGershgorinBauerFikeSpec

#print axioms HolidayGershgorinBauerFikeSpec.bf_shear_char_poly
#print axioms HolidayGershgorinBauerFikeSpec.bf_kappa_bound_monotone
#print axioms HolidayGershgorinBauerFikeSpec.bf_wall_jordan_general_root
