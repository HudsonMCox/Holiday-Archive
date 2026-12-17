import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.KdvSolitonInverseScattering

theorem kdv_pde_exact_algebraic_cancel (k s t : ℝ) : (16 * k ^ 5 * s ^ 2 * t) + 6 * (2 * k ^ 2 * s ^ 2) * (-4 * k ^ 3 * s ^ 2 * t) + 4 * k ^ 5 * (-4 * s ^ 2 * t + 12 * s ^ 4 * t) = 0 := by
  ring

theorem kdv_i3_exact_32_5 : (128 / 15 : ℝ) - 32 / 15 = 32 / 5 := by
  ring

theorem kdv_soliton_peak_exact_two : (4 : ℝ) / 2 = 2 := by
  ring

theorem kdv_soliton_nonneg (k s : ℝ) : 0 ≤ 2 * k ^ 2 * s ^ 2 := by
  nlinarith [sq_nonneg (1 - k), sq_nonneg (1 + k), sq_nonneg (1 - s), sq_nonneg (1 + s), sq_nonneg (1 - k ^ 2), sq_nonneg (1 + k ^ 2), sq_nonneg (1 - k * s), sq_nonneg (1 + k * s), sq_nonneg (1 - s ^ 2), sq_nonneg (1 + s ^ 2), sq_nonneg (k - s), sq_nonneg (k + s), sq_nonneg (k - k ^ 2), sq_nonneg (k + k ^ 2), sq_nonneg (k - k * s), sq_nonneg (k + k * s), sq_nonneg (k - s ^ 2), sq_nonneg (k + s ^ 2), sq_nonneg (s - k ^ 2), sq_nonneg (s + k ^ 2), sq_nonneg (s - k * s), sq_nonneg (s + k * s), sq_nonneg (s - s ^ 2), sq_nonneg (s + s ^ 2), sq_nonneg (k ^ 2 - k * s), sq_nonneg (k ^ 2 + k * s), sq_nonneg (k ^ 2 - s ^ 2), sq_nonneg (k ^ 2 + s ^ 2), sq_nonneg (k * s - s ^ 2), sq_nonneg (k * s + s ^ 2)]

theorem kdv_dispersion_omega_hasDerivAt (xi : ℝ) : HasDerivAt (fun w : ℝ => w ^ 3) (3 * xi ^ 2) xi := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem kdv_invariants_i1_i2_i3_ordered : (4 : ℝ) < 16 / 3 ∧ (16 / 3 : ℝ) < 32 / 5 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem kdv_c4_k1_exact : (4 : ℝ) * (1 : ℝ) ^ 2 = 4 := by
  ring

theorem kdv_soliton_speed_quad_k (k : ℝ) :
    4 * k ^ 2 / 2 = 2 * k ^ 2 := by
  ring

end KoopmanChaosRG.KdvSolitonInverseScattering

#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_pde_exact_algebraic_cancel
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_i3_exact_32_5
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_soliton_peak_exact_two
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_soliton_nonneg
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_dispersion_omega_hasDerivAt
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_invariants_i1_i2_i3_ordered
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_c4_k1_exact
#print axioms KoopmanChaosRG.KdvSolitonInverseScattering.kdv_soliton_speed_quad_k
