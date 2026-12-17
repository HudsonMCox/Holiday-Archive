import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.LyapunovOseledetsBenettin

theorem lyap_cat_det_one : (2 : ℝ) * 1 - 1 * 1 = 1 := by
  ring

theorem lyap_cat_trace_three : (2 : ℝ) + 1 = 3 := by
  ring

theorem lyap_cat_charpoly_disc_five : (3 : ℝ) ^ 2 - 4 * 1 * 1 = 5 := by
  ring

theorem lyap_cat_eig_sum_three (r : ℝ) : (3 + r) / 2 + (3 - r) / 2 = 3 := by
  ring

theorem lyap_henon_det_neg_03 (x : ℝ) : (-2.8 * x) * 0 - 1 * 0.3 = -0.3 := by
  ring

theorem lyap_wall_naive_det_collapse_err_one : |(0 : ℝ) - 1| = 1 := by
  ring

theorem lyap_cat_charpoly_roots (t r : ℝ) (hr : r ^ 2 = 5) (ht : t = (3 + r) / 2) :
    t ^ 2 - 3 * t + 1 = 0 := by
  subst ht
  nlinarith [hr]

end KoopmanChaosRG.LyapunovOseledetsBenettin

#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_cat_det_one
#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_cat_trace_three
#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_cat_charpoly_disc_five
#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_cat_eig_sum_three
#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_henon_det_neg_03
#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_wall_naive_det_collapse_err_one
#print axioms KoopmanChaosRG.LyapunovOseledetsBenettin.lyap_cat_charpoly_roots
