import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.FredholmAlternativeCompactOp

theorem fa_hs_norm_sq_5_4 : (1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 5 / 4 := by
  ring

theorem fa_nonres_lam3_coeff1 : (2 : ℝ) / (1 - 3) = -1 := by
  ring

theorem fa_nonres_lam3_coeff2 : (-3 : ℝ) / (1 - 3 / 2) = 6 := by
  ring

theorem fa_fredholm_det_roots (l : ℝ) : (1 - l) * (1 - l / 2) = 1 - 3 / 2 * l + l ^ 2 / 2 := by
  ring

theorem fa_resonant_kernel_vanishes (c : ℝ) : c - 1 * c = 0 := by
  ring

theorem fa_resonant_compat_coeff2 : (6 : ℝ) - (1 / 2 : ℝ) * 6 = 3 := by
  ring

theorem fa_wall_incompat_l2_lb_one (a2 : ℝ) : 1 ≤ 1 ^ 2 + (a2 / 2) ^ 2 := by
  nlinarith

theorem fa_char_vals_distinct : (1 : ℝ) ≠ 2 ∧ (3 : ℝ) ≠ 1 ∧ (3 : ℝ) ≠ 2 := by
  aesop

theorem fa_det_at_lam3_one : (1 - (3 : ℝ)) * (1 - 3 / 2) = 1 := by
  ring

theorem fa_det_vanishes_at_lam1 : (1 - (1 : ℝ)) * (1 - 1 / 2) = 0 := by norm_num

theorem fa_det_vanishes_at_lam2 : (1 - (2 : ℝ)) * (1 - 2 / 2) = 0 := by norm_num

theorem fa_wall_min_res_exact_one : |(1 : ℝ) - 1| = 0 := by norm_num

end NoncommutativeNonlocal.FredholmAlternativeCompactOp

#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_hs_norm_sq_5_4
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_nonres_lam3_coeff1
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_nonres_lam3_coeff2
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_fredholm_det_roots
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_resonant_kernel_vanishes
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_resonant_compat_coeff2
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_wall_incompat_l2_lb_one
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_char_vals_distinct
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_det_at_lam3_one
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_det_vanishes_at_lam1
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_det_vanishes_at_lam2
#print axioms NoncommutativeNonlocal.FredholmAlternativeCompactOp.fa_wall_min_res_exact_one
