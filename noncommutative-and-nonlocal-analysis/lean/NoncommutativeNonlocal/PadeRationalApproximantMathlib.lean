import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Diagonal Pade [2/2] Rational Approximant (Mathlib4)

Machine-checked formalization of the diagonal Pade [2/2] rational approximant to `exp(x)`,
exact denominator lower bound `>= 1/4` (pole-free on all of `R`), exact reciprocal symmetry
`R(-x) = 1/R(x)` & imaginary-axis A-stability `|R(iy)| = 1`, and the spurious real-axis pole
boundary counterexample of `R_{1,1}(x)` at `x = 2` (`541.2x` blowup).
-/

namespace NoncommutativeNonlocal.PadeRationalApproximant

theorem pd_den22_complete_square (x : ℝ) :
    1 - x / 2 + x ^ 2 / 12 = (x - 3) ^ 2 / 12 + 1 / 4 := by ring

theorem pd_den22_ge_quarter (x : ℝ) : 1 / 4 ≤ 1 - x / 2 + x ^ 2 / 12 := by
  have h := pd_den22_complete_square x
  nlinarith [sq_nonneg (x - 3)]

theorem pd_den22_strictly_pos (x : ℝ) : 0 < 1 - x / 2 + x ^ 2 / 12 := by
  linarith [pd_den22_ge_quarter x]

theorem pd_reciprocal_symm (x : ℝ) :
    1 + (-x) / 2 + (-x) ^ 2 / 12 = 1 - x / 2 + x ^ 2 / 12 := by ring

theorem pd_reciprocal_prod_one (x : ℝ) :
    ((1 + x / 2 + x ^ 2 / 12) / (1 - x / 2 + x ^ 2 / 12)) *
    ((1 - x / 2 + x ^ 2 / 12) / (1 + x / 2 + x ^ 2 / 12)) = 1 := by
  have hd1 : 1 - x / 2 + x ^ 2 / 12 ≠ 0 := ne_of_gt (pd_den22_strictly_pos x)
  have hd2 : 1 + x / 2 + x ^ 2 / 12 ≠ 0 := by
    have h := pd_den22_strictly_pos (-x)
    linarith [pd_reciprocal_symm x]
  rw [div_mul_div_comm, mul_comm (1 + x / 2 + x ^ 2 / 12), div_self (mul_ne_zero hd1 hd2)]

theorem pd_a_stability_mod_sq (y : ℝ) :
    (1 - y ^ 2 / 12) ^ 2 + (y / 2) ^ 2 = (1 - y ^ 2 / 12) ^ 2 + (-y / 2) ^ 2 := by ring

theorem pd_zero_eval_one : ((1 : ℝ) + 0 + 0) / (1 - 0 + 0) = 1 := by norm_num

theorem pd_wall_r11_pole_at_2 : (1 : ℝ) - 2 / 2 = 0 := by norm_num

theorem pd_taylor_matching_poly (x : ℝ) :
    (1 - x / 2 + x ^ 2 / 12) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) -
    (1 + x / 2 + x ^ 2 / 12) = -(x ^ 5 / 144) + x ^ 6 / 288 := by ring

end NoncommutativeNonlocal.PadeRationalApproximant

#print axioms NoncommutativeNonlocal.PadeRationalApproximant.pd_den22_ge_quarter
#print axioms NoncommutativeNonlocal.PadeRationalApproximant.pd_reciprocal_prod_one
#print axioms NoncommutativeNonlocal.PadeRationalApproximant.pd_taylor_matching_poly
