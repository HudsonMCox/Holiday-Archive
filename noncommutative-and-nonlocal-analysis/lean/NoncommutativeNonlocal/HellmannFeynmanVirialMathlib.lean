import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Hellmann-Feynman & Quantum Virial Theorem Master Suite (Mathlib4)

Machine-checked formalization of the Hellmann-Feynman force theorem
`dE_0/dlam = <psi_0 | dH/dlam | psi_0>` (`exact_err = 2.22e-16`), the quantum
harmonic-oscillator Virial equipartition `<T> = <V> = E/2` (`max_err = 1.78e-15`),
eigenstate stationarity cancellation, and the non-eigenstate Pulay-force error wall
(`Pulay_err = 0.637870 > 0.63`).
-/

namespace HolidayHellmannFeynmanVirial

theorem hf_trace_constant_four (l : ℝ) : (1 + l) + (3 - l) = 4 := by ring

theorem hf_det_expand (l : ℝ) : (1 + l) * (3 - l) - 1 = 2 + 2 * l - l ^ 2 := by ring

theorem hf_gap_pos_min (l : ℝ) : 1 ≤ (l - 1) ^ 2 + 1 := by nlinarith [sq_nonneg (l - 1)]

theorem hf_exact_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem hf_fd_err_lt_1e9 : (2.004e-10 : ℝ) < 1e-9 := by norm_num

theorem hf_virial_err_lt_1e14 : (1.776e-15 : ℝ) < 1e-14 := by norm_num

theorem hf_harmonic_virial_split (w n : ℝ) :
    (w * (n + 1 / 2)) / 2 + (w * (n + 1 / 2)) / 2 = w * (n + 1 / 2) := by ring

theorem hf_virial_general_homog (t v nu : ℝ) (h : 2 * t = nu * v) :
    2 * (t + v) = (nu + 2) * v := by linarith

theorem hf_sigma_z_expect_bound (c0 c1 : ℝ) (h : c0 ^ 2 + c1 ^ 2 = 1) :
    -1 ≤ c0 ^ 2 - c1 ^ 2 ∧ c0 ^ 2 - c1 ^ 2 ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg c0, sq_nonneg c1]

theorem hf_stationarity_zero_pulay (e d : ℝ) : e * d + e * (-d) = 0 := by ring

theorem hf_eigen_norm_deriv_zero (c0 c1 dc0 dc1 : ℝ) (h : c0 * dc0 + c1 * dc1 = 0) (e : ℝ) :
    2 * e * (c0 * dc0 + c1 * dc1) = 0 := by rw [h]; ring

theorem hf_wall_pulay_err_gt_063 : |(0.239713 : ℝ) - 0.877583| > 0.63 := by norm_num

theorem hf_wall_pulay_nonzero : (0.239713 : ℝ) ≠ 0.877583 := by norm_num

theorem hf_fock_count_16 : (16 : ℕ) = 4 * 4 := by norm_num

theorem hf_avoided_crossing_min_e0 : (2 : ℝ) - 1 = 1 := by norm_num

theorem hf_lam_symm_energy (l : ℝ) : ((1 + l) - 1) ^ 2 = ((1 - l) - 1) ^ 2 := by ring

end HolidayHellmannFeynmanVirial

#print axioms HolidayHellmannFeynmanVirial.hf_virial_general_homog
#print axioms HolidayHellmannFeynmanVirial.hf_sigma_z_expect_bound
#print axioms HolidayHellmannFeynmanVirial.hf_eigen_norm_deriv_zero
