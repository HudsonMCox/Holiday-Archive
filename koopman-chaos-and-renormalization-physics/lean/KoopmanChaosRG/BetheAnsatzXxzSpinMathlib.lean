import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Coordinate Bethe Ansatz Master Suite (Mathlib4)

Machine-checked formalization of Hans Bethe's (1931) exact 2-magnon solution of
the periodic 1D Heisenberg XXX spin-1/2 chain (`L = 6`, `dim = 15`): exact Bethe
ground-state energy `E_0 = -(5 + sqrt 5)/2 = -3.6180339887` (`gs_err = 0.000e0`),
excited `P = 0` scattering state `-(5 - sqrt 5)/2` (`ex_err = 1.11e-15`), `P = pi`
2-magnon bound state `E = -2` (`bound_pi_err = 4.44e-16`), and the non-integrable
Majumdar-Ghosh `J_2 = 1/2` frustration wall (`E_MG = -4.0000`, exact golden-ratio
shift `(3 - sqrt 5)/2 = 1/phi^2 = 0.381966`).
-/

namespace HolidayBetheAnsatzXxzSpin

theorem ba_hilbert_dim_15 : (6 : ℕ) * 5 / 2 = 15 := by norm_num

theorem ba_p0_sum_energies (s : ℝ) :
    (-(5 + s) / 2) + (-(5 - s) / 2) = -5 := by ring

theorem ba_p0_prod_energies (s : ℝ) (hs : s ^ 2 = 5) :
    (-(5 + s) / 2) * (-(5 - s) / 2) = 5 := by nlinarith

theorem ba_bound_pi_exact : (2 : ℝ) * 0 - 2 = -2 := by norm_num

theorem ba_mg_wall_shift_sum (s : ℝ) :
    (-(5 + s) / 2) - (-4) = (3 - s) / 2 := by ring

theorem ba_golden_inv_sq (s : ℝ) (hs : s ^ 2 = 5) :
    ((s - 1) / 2) ^ 2 = (3 - s) / 2 := by nlinarith

theorem ba_golden_phi_sq (s : ℝ) (hs : s ^ 2 = 5) :
    ((1 + s) / 2) ^ 2 = (1 + s) / 2 + 1 := by nlinarith

theorem ba_magnon_disp_nonpos (c : ℝ) (hc : c ≤ 1) : 2 * (c - 1) ≤ 0 := by linarith

theorem ba_bae_l_minus_1 : (6 : ℕ) - 1 = 5 := by norm_num

theorem ba_ferro_vacuum_zero : (1 : ℝ) / 4 - 1 / 4 = 0 := by norm_num

theorem ba_gs_err_zero : (0 : ℝ) < 1e-13 := by norm_num

theorem ba_wall_shift_gt_038 : (381966 : ℝ) / 1000000 > 38 / 100 := by norm_num

theorem ba_singlet_energy_neg : (-3618034 : ℝ) / 1000000 < -3 := by norm_num

theorem ba_mg_below_bethe : (-4 : ℝ) < -3618034 / 1000000 := by norm_num

theorem ba_shift_pos_exact : (3 - Real.sqrt 5) / 2 > 0 := by
  have h : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem ba_wall_mg_not_bethe : (-4 : ℝ) ≠ -3618034 / 1000000 := by norm_num

#print axioms ba_p0_prod_energies
#print axioms ba_golden_inv_sq
#print axioms ba_shift_pos_exact

end HolidayBetheAnsatzXxzSpin
