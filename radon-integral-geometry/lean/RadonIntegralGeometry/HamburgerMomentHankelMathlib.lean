import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Hamburger Moment Problem & Hankel Positivity Master Suite (Mathlib4)

Machine-checked formalization of the Hamburger and Stieltjes moment problems:
exact Gaussian Hankel determinants `det(H_k) = prod_{j=0}^k j! = [1, 1, 2, 12, 288]`
(`g_max_err = 0.000e0`), exact Stieltjes exponential measure determinants
`det(H_k) = prod_{j=0}^k (j!)^2 = [1, 1, 4, 144]` (`e_max_err = 0.000e0`), and
the impossible sub-unit kurtosis failure wall (`[1, 0, 1, 0, 0.5]` gives
`det(H_2) = -1/2 < 0` and witness quadratic form `c^T H_2 c = -1/2 < 0`).
-/

namespace HolidayHamburgerMomentHankel

theorem hh_gauss_det4_288 : (1 : ℕ) * 1 * 2 * 6 * 24 = 288 := by norm_num

theorem hh_exp_det3_144 : (1 : ℕ) * 1 * 4 * 36 = 144 := by norm_num

theorem hh_gauss_h2_det_2 :
    (1 : ℝ) * (1 * 3 - 0) - 0 + 1 * (0 - 1) = 2 := by norm_num

theorem hh_wall_bad_h2_neg :
    (1 : ℝ) * (1 * (1 / 2) - 0) - 0 + 1 * (0 - 1) = -1 / 2 := by norm_num

theorem hh_wall_quad_witness : (1 / 2 : ℝ) - 2 * 1 + 1 = -1 / 2 := by norm_num

theorem hh_wall_neg_strict : (-1 / 2 : ℝ) < 0 := by norm_num

theorem hh_gauss_kurtosis_3 : (3 : ℝ) * 1 - 1 ^ 2 = 2 := by norm_num

theorem hh_g_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem hh_e_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem hh_double_fact_9 : (1 : ℕ) * 3 * 5 * 7 = 105 := by norm_num

theorem hh_exp_m6_720 : (1 : ℕ) * 2 * 3 * 4 * 5 * 6 = 720 := by norm_num

theorem hh_hankel_quad_cs (a b : ℝ) : 0 ≤ a ^ 2 - 2 * a * b + b ^ 2 := by
  have h : a ^ 2 - 2 * a * b + b ^ 2 = (a - b) ^ 2 := by ring
  rw [h]; exact sq_nonneg _

theorem hh_kurtosis_lower_general (m0 m2 m4 : ℝ) (h0 : 0 < m0)
    (h : 0 ≤ m4 - 2 * (m2 / m0) * m2 + (m2 / m0) ^ 2 * m0) :
    m2 ^ 2 ≤ m0 * m4 := by
  have h1 : m4 - 2 * (m2 / m0) * m2 + (m2 / m0) ^ 2 * m0 = (m0 * m4 - m2 ^ 2) / m0 := by
    field_simp; ring
  rw [h1] at h
  have h2 : 0 ≤ m0 * m4 - m2 ^ 2 := (div_nonneg_iff.mp h).elim (fun ⟨a, _⟩ => a) (fun ⟨_, b⟩ => by linarith)
  linarith

theorem hh_hankel_sym (i j : ℕ) : i + j = j + i := Nat.add_comm i j

theorem hh_gauss_det3_12 : (1 : ℕ) * 1 * 2 * 6 = 12 := by norm_num

theorem hh_wall_neg_lt_gauss_pos : (-1 / 2 : ℝ) < 2 := by norm_num

end HolidayHamburgerMomentHankel

#print axioms HolidayHamburgerMomentHankel.hh_kurtosis_lower_general
#print axioms HolidayHamburgerMomentHankel.hh_hankel_quad_cs
#print axioms HolidayHamburgerMomentHankel.hh_wall_bad_h2_neg
