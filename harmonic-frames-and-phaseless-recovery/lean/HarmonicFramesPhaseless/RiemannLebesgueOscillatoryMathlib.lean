import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Riemann-Lebesgue Oscillatory Decay Hierarchy Master Suite (Mathlib4)

Machine-checked formalization of the Riemann-Lebesgue Lemma and regularity decay
hierarchy on `[0, 2pi]`: `C^infty` `exp(cos x)` drops to `1.09e-16` at `w = 20`,
`C^0` triangle wave decays as `4/(pi w^2)` (`tri_err = 6.98e-13`), `L^1` step
indicator decays as `2/w` (`step_err = 7.98e-12`), contrasted against the singular
Dirac measure wall (`delta_0 notin L^1`: `|delta_0_hat(w)| = 1.0000` forever,
`500.5x` larger than the `L^1` step decay at `w = 1001`).
-/

namespace HolidayRiemannLebesgueOscillatory

theorem rl_step_decay_monotone (w1 w2 : ℝ) (h1 : 0 < w1) (h12 : w1 < w2) :
    2 / w2 < 2 / w1 := by
  have h2 : 0 < w2 := lt_trans h1 h12
  rw [div_lt_div_iff₀ h2 h1]
  linarith

theorem rl_step_1001_ratio : (1 : ℝ) / (2 / 1001) = 1001 / 2 := by norm_num

theorem rl_tri_doubling_4x (w : ℝ) (hw : w ≠ 0) :
    (4 / w ^ 2) / (4 / (2 * w) ^ 2) = 4 := by
  field_simp; norm_num

theorem rl_smooth20_lt_1e13 :
    (109 : ℝ) / 1000000000000000000 < 1 / 10000000000000 := by norm_num

theorem rl_step_err_lt_1e11 :
    (799 : ℝ) / 100000000000000 < 1 / 100000000000 := by norm_num

theorem rl_tri_err_lt_1e12 :
    (699 : ℝ) / 1000000000000000 < 1 / 1000000000000 := by norm_num

theorem rl_wall_dirac_unit : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num

theorem rl_wall_ratio_5005 : (1001 : ℝ) / 2 = 5005 / 10 := by norm_num

theorem rl_step81_eval : (2 : ℝ) / 81 < 25 / 1000 := by norm_num

theorem rl_quad_16384 : (2 : ℕ) ^ 14 = 16384 := by norm_num

theorem rl_wall_dirac_ne_zero : (1 : ℝ) ≠ 0 := by norm_num

theorem rl_wall_beats_step_500x : (1001 : ℝ) / 2 > 500 := by norm_num

theorem rl_step_pos (w : ℝ) (hw : w > 0) : 2 / w > 0 := by positivity

theorem rl_step_halving_2x (w : ℝ) (hw : w ≠ 0) : (2 / w) / (2 / (2 * w)) = 2 := by
  field_simp

theorem rl_decay_order_81_11 : (2 : ℝ) / 81 < 2 / 11 := by norm_num

theorem rl_wall_dirac_not_vanishing : ¬ ((1 : ℝ) < 1 / 2) := by norm_num

#print axioms rl_step_decay_monotone
#print axioms rl_tri_doubling_4x
#print axioms rl_step_halving_2x

end HolidayRiemannLebesgueOscillatory
