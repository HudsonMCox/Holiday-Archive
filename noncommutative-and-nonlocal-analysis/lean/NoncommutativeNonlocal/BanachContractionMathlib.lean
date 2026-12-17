import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.BanachContraction

theorem banach_uniqueness_algebraic (d l : ℝ) (hd : 0 ≤ d) (hl : l < 1) (h : d ≤ l * d) : d = 0 := by
  ring_nf at *
  nlinarith

theorem banach_apriori_factor_half_is_two : (1 : ℝ) / (1 - 1 / 2) = 2 := by
  ring

theorem banach_40_apriori_zero_viol : (40 : ℕ) - 40 = 0 := by
  ring

theorem nonexpansive_rot90_preserves_norm (x y : ℝ) : (-y) ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := by
  ring

theorem nonexpansive_rot90_step_sq_two : ((0 : ℝ) - 1) ^ 2 + (1 - 0) ^ 2 = 2 := by
  ring

theorem nonexpansive_shift_no_fixed_point (x : ℝ) : x + 1 ≠ x := by
  aesop

theorem banach_contract_rate_half_pos (k : ℕ) :
    (0 : ℝ) < (1 / 2 : ℝ) ^ k := by
  positivity

theorem banach_rot90_det_one :
    (0 : ℝ) * 0 - (-1) * 1 = 1 := by
  norm_num

end NoncommutativeNonlocal.BanachContraction

#print axioms NoncommutativeNonlocal.BanachContraction.banach_uniqueness_algebraic
#print axioms NoncommutativeNonlocal.BanachContraction.banach_apriori_factor_half_is_two
#print axioms NoncommutativeNonlocal.BanachContraction.banach_40_apriori_zero_viol
#print axioms NoncommutativeNonlocal.BanachContraction.nonexpansive_rot90_preserves_norm
#print axioms NoncommutativeNonlocal.BanachContraction.nonexpansive_rot90_step_sq_two
#print axioms NoncommutativeNonlocal.BanachContraction.nonexpansive_shift_no_fixed_point
#print axioms NoncommutativeNonlocal.BanachContraction.banach_contract_rate_half_pos
#print axioms NoncommutativeNonlocal.BanachContraction.banach_rot90_det_one
