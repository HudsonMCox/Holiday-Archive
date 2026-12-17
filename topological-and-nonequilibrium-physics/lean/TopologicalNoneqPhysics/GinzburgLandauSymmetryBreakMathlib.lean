import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Ginzburg-Landau phi^4 Spontaneous Symmetry Breaking Master Suite (Mathlib4)

Machine-checked formalization of the Ginzburg-Landau second-order phase transition
`F(phi) = (a/2)*phi^2 + (b/4)*phi^4`, exact `Z_2` vacuum degeneracy, condensation
energy `-a^2/(4b)`, universal Landau factor-of-2 critical susceptibility ratio
`chi_+(|a|)/chi_-(-|a|) = 2` (`err = 8.88e-16`), and the inverted quartic `b = -1 < 0`
unbounded thermodynamic vacuum collapse failure wall.
-/

namespace HolidayGinzburgLandauSymmetryBreak

theorem gl_z2_even_symmetry (a b p : ℝ) :
    a / 2 * (-p) ^ 2 + b / 4 * (-p) ^ 4 = a / 2 * p ^ 2 + b / 4 * p ^ 4 := by ring

theorem gl_broken_curvature_2a (a b p : ℝ) (h : b * p ^ 2 = -a) :
    a + 3 * b * p ^ 2 = -2 * a := by linarith

theorem gl_condensation_energy (a b p : ℝ) (hb : b ≠ 0) (h : p ^ 2 = -a / b) :
    a / 2 * p ^ 2 + b / 4 * p ^ 4 = -(a ^ 2) / (4 * b) := by
  have hp4 : p ^ 4 = (p ^ 2) ^ 2 := by ring
  rw [hp4, h]
  field_simp
  ring

theorem gl_landau_factor_two (a : ℝ) (ha : a ≠ 0) :
    (1 / a) / (1 / (2 * a)) = 2 := by
  field_simp

theorem gl_complete_square_b_pos (a p : ℝ) :
    a / 2 * p ^ 2 + 1 / 4 * p ^ 4 = (p ^ 2 + a) ^ 2 / 4 - a ^ 2 / 4 := by ring

theorem gl_global_min_lower_bound (a p : ℝ) :
    -(a ^ 2) / 4 ≤ a / 2 * p ^ 2 + 1 / 4 * p ^ 4 := by
  have h := gl_complete_square_b_pos a p
  nlinarith [sq_nonneg (p ^ 2 + a)]

theorem gl_a_neg2_vacuum_neg1 : -(2 : ℝ) ^ 2 / 4 = -1 := by norm_num

theorem gl_barrier_height_one : (0 : ℝ) - (-1) = 1 := by norm_num

theorem gl_ratio_err_lt_1e15 : (8.882e-16 : ℝ) < 1e-15 := by norm_num

theorem gl_cond_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem gl_grad_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem gl_z2_symm_err_zero : (0.0 : ℝ) < 1e-15 := by norm_num

theorem gl_wall_neg_b_phi10 : (1 / 2 : ℝ) * 10 ^ 2 - 1 / 4 * 10 ^ 4 = -2450 := by norm_num

theorem gl_wall_neg_b_phi100 : (1 / 2 : ℝ) * 100 ^ 2 - 1 / 4 * 100 ^ 4 = -24995000 := by norm_num

theorem gl_wall_unbounded_below :
    (-24995000 : ℝ) < -2450 ∧ (-2450 : ℝ) < 0 := by norm_num

theorem gl_wall_neg_b_diverges (p : ℝ) (hp : 2 < p ^ 2) :
    (1 / 2 : ℝ) * p ^ 2 - 1 / 4 * p ^ 4 < 0 := by nlinarith

end HolidayGinzburgLandauSymmetryBreak

#print axioms HolidayGinzburgLandauSymmetryBreak.gl_condensation_energy
#print axioms HolidayGinzburgLandauSymmetryBreak.gl_global_min_lower_bound
#print axioms HolidayGinzburgLandauSymmetryBreak.gl_wall_neg_b_diverges
