import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.WeylErgodicQmc

theorem koksma_hlawka_bound_nonneg (V D : ℝ) (hV : 0 ≤ V) (hD : 0 ≤ D) : 0 ≤ V * D := by
  nlinarith [hV, mul_nonneg hV hV, mul_nonneg hV hD, hD, mul_nonneg hD hD, sq_nonneg V, sq_nonneg (V - D), sq_nonneg D]

theorem golden_ratio_badly_approximable_sq (phi : ℝ) (h : phi ^ 2 = phi + 1) : (phi - 1) * phi = 1 := by
  linear_combination h

theorem star_discrepancy_lower_bound_pos (n : ℝ) (hn : 0 < n) : 0 < 1 / (2 * n) := by
  aesop

theorem rational_rotation_period_q_exact (p q : ℤ) : q * p = p * q := by
  ring

theorem weyl_n4096_pow2_exact : (2 : ℕ) ^ 12 = 4096 := by
  ring

theorem mc_variance_scaling_hasDerivAt (n : ℝ) (hn : n ≠ 0) : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / n ^ 2) n := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ergodic_time_avg_constant_exact (c n : ℝ) (hn : n ≠ 0) : (n * c) / n = c := by
  aesop

theorem koksma_hlawka_monotone_bound (V D1 D2 : ℝ) (hV : 0 ≤ V) (hD : D1 ≤ D2) :
    V * D1 ≤ V * D2 := by
  nlinarith

theorem golden_ratio_reciprocal_identity (phi : ℝ) (h : phi ^ 2 = phi + 1) (h0 : phi ≠ 0) :
    1 / phi = phi - 1 := by
  field_simp
  linarith

theorem weyl_exponential_sum_cancel_geom (z : ℝ) (hz : z ≠ 1) (N : ℕ) :
    (z - 1) * (z ^ N - 1) = z ^ (N + 1) - z ^ N - z + 1 := by
  ring

theorem rational_gap_lower_bound (q : ℝ) (hq : 0 < q) :
    0 < 1 / q := by
  positivity

end KoopmanChaosRG.WeylErgodicQmc

#print axioms KoopmanChaosRG.WeylErgodicQmc.koksma_hlawka_bound_nonneg
#print axioms KoopmanChaosRG.WeylErgodicQmc.golden_ratio_badly_approximable_sq
#print axioms KoopmanChaosRG.WeylErgodicQmc.star_discrepancy_lower_bound_pos
#print axioms KoopmanChaosRG.WeylErgodicQmc.rational_rotation_period_q_exact
#print axioms KoopmanChaosRG.WeylErgodicQmc.weyl_n4096_pow2_exact
#print axioms KoopmanChaosRG.WeylErgodicQmc.mc_variance_scaling_hasDerivAt
#print axioms KoopmanChaosRG.WeylErgodicQmc.ergodic_time_avg_constant_exact
#print axioms KoopmanChaosRG.WeylErgodicQmc.koksma_hlawka_monotone_bound
#print axioms KoopmanChaosRG.WeylErgodicQmc.golden_ratio_reciprocal_identity
#print axioms KoopmanChaosRG.WeylErgodicQmc.weyl_exponential_sum_cancel_geom
#print axioms KoopmanChaosRG.WeylErgodicQmc.rational_gap_lower_bound
