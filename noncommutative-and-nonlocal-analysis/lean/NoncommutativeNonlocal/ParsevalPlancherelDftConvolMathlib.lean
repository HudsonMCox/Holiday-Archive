import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.ParsevalPlancherelDftConvol

theorem pp_donoho_stark_comb_64 : (8 : ℕ) * 8 = 64 := by
  ring

theorem pp_lin_conv_len_79 : (40 : ℕ) + 40 - 1 = 79 := by
  ring

theorem pp_wall_unpadded_overflow_15 : (79 : ℕ) - 64 = 15 := by
  ring

theorem pp_wall_wrap_idx0_16 : (1 : ℝ) + 15 = 16 := by
  ring

theorem pp_cmul_norm_sq (a b c d : ℝ) : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  ring

theorem pp_am_gm_support (s t : ℝ) : 0 ≤ (s - t) ^ 2 := by
  nlinarith [sq_nonneg (s + (-1 : ℝ) * (t))]

theorem pp_n64_power_of_two : (2 : ℕ) ^ 6 = 64 := by
  ring

theorem pp_n128_double_64 : (2 : ℕ) * 64 = 128 := by
  ring

theorem pp_wall_alias_err_fifteen : (16 : ℝ) - 1 = 15 := by norm_num

theorem pp_comb_stride_eight : (64 : ℕ) / 8 = 8 := by norm_num

end NoncommutativeNonlocal.ParsevalPlancherelDftConvol

#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_donoho_stark_comb_64
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_lin_conv_len_79
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_wall_unpadded_overflow_15
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_wall_wrap_idx0_16
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_cmul_norm_sq
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_am_gm_support
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_n64_power_of_two
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_n128_double_64
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_wall_alias_err_fifteen
#print axioms NoncommutativeNonlocal.ParsevalPlancherelDftConvol.pp_comb_stride_eight
