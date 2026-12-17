import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.LaplaceResonanceDamping

theorem critical_damping_discriminant_zero (w0 : ℝ) : (2 * 1 * w0) ^ 2 - 4 * w0 ^ 2 = 0 := by
  ring

theorem underdamped_discriminant_neg (z : ℝ) (h0 : 0 ≤ z) (h1 : z < 1) : (2 * z) ^ 2 - 4 < 0 := by
  nlinarith

theorem overdamped_discriminant_pos (z : ℝ) (h1 : 1 < z) : 0 < (2 * z) ^ 2 - 4 := by
  nlinarith

theorem crit_damping_double_pole_factor (s w0 : ℝ) : s ^ 2 + 2 * w0 * s + w0 ^ 2 = (s + w0) ^ 2 := by
  ring

theorem laplace_denom_sq_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a), sq_nonneg (b)]

theorem laplace_gain_w0_pos (z : ℝ) (hz : 0 < z) :
    0 < 1 / (2 * z) := by
  positivity

end KoopmanChaosRG.LaplaceResonanceDamping

#print axioms KoopmanChaosRG.LaplaceResonanceDamping.critical_damping_discriminant_zero
#print axioms KoopmanChaosRG.LaplaceResonanceDamping.underdamped_discriminant_neg
#print axioms KoopmanChaosRG.LaplaceResonanceDamping.overdamped_discriminant_pos
#print axioms KoopmanChaosRG.LaplaceResonanceDamping.crit_damping_double_pole_factor
#print axioms KoopmanChaosRG.LaplaceResonanceDamping.laplace_denom_sq_nonneg
#print axioms KoopmanChaosRG.LaplaceResonanceDamping.laplace_gain_w0_pos
