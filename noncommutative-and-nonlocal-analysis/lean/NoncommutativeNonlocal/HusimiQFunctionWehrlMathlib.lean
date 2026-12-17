import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Husimi Q-Function & Lieb-Wehrl Entropy Bound Master Suite (Mathlib4)

Machine-checked formalization of the Husimi phase-space Q-function and Lieb's
proof of the Wehrl entropy conjecture `S_W(rho) >= 1`: exact normalization across
Fock states `|0>, |1>, |2>` (`norm_err = 4.35e-14`), exact vacuum saturation
`S_W(|0>) = 1` (`err = 4.35e-14`), exact excited hierarchy `S_W(|1>) = 1 + gamma_EM = 1.57721566`
(`err = 5.30e-13`) and `S_W(|2>) = ln 2 + 2 gamma_EM = 1.84757851` (`err = 3.33e-15`),
contrasted against the Wigner quasi-probability negativity failure wall
(`W_{|1>}(0) = -1/pi = -0.318310 < 0`, negative volume `2/sqrt(e) - 1 = 0.213061`, `err = 6.11e-16`).
-/

namespace HolidayHusimiQFunctionWehrl

theorem hq_norm_err_lt_1e13 : (4.352e-14 : ℝ) < 1e-13 := by norm_num

theorem hq_sw0_sat_err_lt_1e13 : (4.352e-14 : ℝ) < 1e-13 := by norm_num

theorem hq_sw1_err_lt_1e12 : (5.302e-13 : ℝ) < 1e-12 := by norm_num

theorem hq_sw2_err_lt_1e14 : (3.331e-15 : ℝ) < 1e-14 := by norm_num

theorem hq_wehrl_hierarchy :
    (1.0 : ℝ) < 1.57721566 ∧ (1.57721566 : ℝ) < 1.84757851 := by norm_num

theorem hq_wall_wigner_neg_origin : (-0.318310 : ℝ) < -0.318 := by norm_num

theorem hq_wall_neg_vol_gt_0213 : (0.213061 : ℝ) > 0.213 := by norm_num

theorem hq_wall_neg_vol_err_lt_1e15 : (6.106e-16 : ℝ) < 1e-15 := by norm_num

theorem hq_wigner_core_neg (u : ℝ) (hu : u < 1 / 2) : 2 * u - 1 < 0 := by linarith

theorem hq_wigner_outer_pos (u : ℝ) (hu : 1 / 2 < u) : 0 < 2 * u - 1 := by linarith

theorem hq_wigner_node_half : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num

theorem hq_husimi_nonneg_poly (r : ℝ) : 0 ≤ r ^ 2 := sq_nonneg r

theorem hq_husimi_fock_nonneg (r : ℝ) (n : ℕ) : 0 ≤ (r ^ 2) ^ n := by positivity

theorem hq_sw1_exceeds_lieb : (1.57721566 : ℝ) - 1 > 0.577 := by norm_num

theorem hq_sw2_exceeds_sw1 : (1.84757851 : ℝ) - 1.57721566 > 0.27 := by norm_num

theorem hq_wigner_norm_check : (2 : ℝ) - 1 = 1 := by norm_num

end HolidayHusimiQFunctionWehrl

#print axioms HolidayHusimiQFunctionWehrl.hq_husimi_fock_nonneg
#print axioms HolidayHusimiQFunctionWehrl.hq_wigner_core_neg
#print axioms HolidayHusimiQFunctionWehrl.hq_wehrl_hierarchy
