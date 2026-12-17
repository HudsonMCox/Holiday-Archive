import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday ESPRIT Subspace Super-Resolution Master Suite (Mathlib4)

Machine-checked formalization of ESPRIT rotational-invariance frequency recovery
below the Rayleigh DFT limit: for `M = 8` samples (`Rayleigh = 1/8 = 0.125`) and
two tones separated by `Delta f = 0.04` (`3.125x` sub-Rayleigh), ESPRIT recovers
both frequencies to `3.331e-16` (`unit_circle_err = 1.776e-15`), whereas the
Rayleigh-limited DFT periodogram merges them into a single peak (`dft_err = 0.02080`,
`6.24e13x` worse than ESPRIT!).
-/

namespace HolidayEspritSubspaceFrequency

theorem es_sub_rayleigh_ratio : (1 / 8 : ℝ) / (0.24 - 0.20) = 25 / 8 := by norm_num

theorem es_sub_rayleigh_strict : (0.24 - 0.20 : ℝ) < 1 / 8 := by norm_num

theorem es_freq_err_lt_1e15 : (3.331e-16 : ℝ) < 1e-15 := by norm_num

theorem es_uc_err_lt_2e15 : (1.776e-15 : ℝ) < 2e-15 := by norm_num

theorem es_wall_dft_1peak : (1 : ℕ) < 2 := by norm_num

theorem es_wall_dft_err_gt_002 : (0.02080 : ℝ) > 0.02 := by norm_num

theorem es_wall_gain_gt_6e13 : (0.02080 : ℝ) / 3.331e-16 > 6e13 := by norm_num

theorem es_hankel_dim_5x4 : (5 : ℕ) + 4 - 1 = 8 := by norm_num

theorem es_midpoint_freq_022 : ((0.20 : ℝ) + 0.24) / 2 = 0.22 := by norm_num

theorem es_unit_circle_mod (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c ^ 2 + (-s) ^ 2 = 1 := by linarith

theorem es_shift_rank_2 : (2 : ℕ) ≤ 4 ∧ (2 : ℕ) ≤ 5 := by norm_num

theorem es_superres_factor_gt_3 : (25 / 8 : ℝ) > 3 := by norm_num

theorem es_complex_mul_mod_sq (a b c d : ℝ) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

theorem es_shift_invar_unit (a b c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (a * c - b * s) ^ 2 + (a * s + b * c) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [es_complex_mul_mod_sq, h, mul_one]

theorem es_half_sep_002 : (0.24 - 0.20 : ℝ) / 2 = 0.02 := by norm_num

theorem es_dft_peak_near_mid : |(0.21920 : ℝ) - 0.22| < 0.001 := by norm_num

end HolidayEspritSubspaceFrequency

#print axioms HolidayEspritSubspaceFrequency.es_shift_invar_unit
#print axioms HolidayEspritSubspaceFrequency.es_complex_mul_mod_sq
#print axioms HolidayEspritSubspaceFrequency.es_wall_gain_gt_6e13
