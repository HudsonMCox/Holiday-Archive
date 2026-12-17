import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.FloquetMathieuParametricRes

theorem fm_sl2_charpoly_disc (t : ℝ) (h : t < -2) : 0 < t ^ 2 - 4 := by
  nlinarith

theorem fm_vieta_prod_one (m1 m2 : ℝ) (h : m1 * m2 = 1) (hm : m1 ≠ 0) : m2 = 1 / m1 := by
  field_simp; ring
  nlinarith

theorem fm_avg_disc_marginal : (-2 : ℝ) ^ 2 - 4 = 0 := by
  ring

theorem fm_period_ratio_1_to_2 : (2 : ℝ) / 1 = 2 := by
  ring

end KoopmanChaosRG.FloquetMathieuParametricRes

#print axioms KoopmanChaosRG.FloquetMathieuParametricRes.fm_sl2_charpoly_disc
#print axioms KoopmanChaosRG.FloquetMathieuParametricRes.fm_vieta_prod_one
#print axioms KoopmanChaosRG.FloquetMathieuParametricRes.fm_avg_disc_marginal
#print axioms KoopmanChaosRG.FloquetMathieuParametricRes.fm_period_ratio_1_to_2
