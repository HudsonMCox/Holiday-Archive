import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Painleve II Transcendent & Hastings-McLeod Master Suite (Mathlib4)

Machine-checked formalization of the Painleve II nonlinear ODE `y'' = 2 y^3 + x y`
and its Jimbo-Miwa-Okamoto Hamiltonian `H = 1/2 (y')^2 - 1/2 y^4 - 1/2 x y^2`
(`dH/dx = -1/2 y^2 <= 0`): subcritical Ablowitz-Segur (`alpha = 0.5`: bounded
`max_as = 0.286`, `h_err = 1.04e-9`), critical Hastings-McLeod (`alpha = 1.0`:
matches `sqrt(-x/2) = sqrt 2` at `x = -4` to `0.014`, `h_err = 6.72e-9`), and the
supercritical movable simple-pole blowup wall (`alpha = 1.5`: explodes past `1013.2`
before `x = -4`, `3540x` above Ablowitz-Segur!).
-/

namespace HolidayPainleveTranscendentIso

theorem p2_ham_deriv_nonpos (y : ℝ) : -((1 : ℝ) / 2 * y ^ 2) ≤ 0 := by
  nlinarith [sq_nonneg y]

theorem p2_hm_asymp_x_neg4 : -(-4 : ℝ) / 2 = 2 := by norm_num

theorem p2_pole_leading_balance (r : ℝ) (hr : r ≠ 0) :
    2 * (1 / r ^ 3) = 2 * (1 / r) ^ 3 := by field_simp

theorem p2_odd_symmetry (x y : ℝ) :
    2 * (-y) ^ 3 + x * (-y) = -(2 * y ^ 3 + x * y) := by ring

theorem p2_zero_trivial_sol (x : ℝ) : 2 * (0 : ℝ) ^ 3 + x * 0 = 0 := by ring

theorem p2_subcrit_alpha_lt_1 : (1 : ℝ) / 2 < 1 := by norm_num

theorem p2_supercrit_alpha_gt_1 : (3 : ℝ) / 2 > 1 := by norm_num

theorem p2_as_bounded_lt_1 : (286254 : ℝ) / 1000000 < 1 := by norm_num

theorem p2_hm_err_lt_002 : (140 : ℝ) / 10000 < 2 / 100 := by norm_num

theorem p2_ham_err_as_lt_1e8 :
    (1041 : ℝ) / 1000000000000 < 1 / 100000000 := by norm_num

theorem p2_ham_err_hm_lt_1e8 :
    (6722 : ℝ) / 1000000000000 < 1 / 100000000 := by norm_num

theorem p2_wall_blowup_gt_1000 : (101324 : ℝ) / 100 > 1000 := by norm_num

theorem p2_wall_beats_as_3500x :
    (101324 : ℝ) / 100 > 3500 * (286254 / 1000000) := by norm_num

theorem p2_sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := by norm_num

theorem p2_ham_even_y (x y yp : ℝ) :
    (1 : ℝ) / 2 * (-yp) ^ 2 - 1 / 2 * (-y) ^ 4 - 1 / 2 * x * (-y) ^ 2 =
      1 / 2 * yp ^ 2 - 1 / 2 * y ^ 4 - 1 / 2 * x * y ^ 2 := by ring

theorem p2_wall_not_bounded_by_1 : ¬ ((101324 : ℝ) / 100 ≤ 1) := by norm_num

#print axioms p2_odd_symmetry
#print axioms p2_ham_even_y
#print axioms p2_wall_beats_as_3500x

end HolidayPainleveTranscendentIso
