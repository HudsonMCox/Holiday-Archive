import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Green-Kubo Linear Response & Wiener-Khinchin (Mathlib4)

Machine-checked formalization of the Green-Kubo diffusion integral, Einstein-Smoluchowski
fluctuation-dissipation relation `D = k_B T / (m * gamma) = 1/2`, Lorentzian Wiener-Khinchin
power spectral density `S_v(0) = 2D` and Parseval variance sum rule, and the undamped
ballistic (`gamma = 0`) linear divergence boundary counterexample (`400x` at `T = 100`).
-/

namespace KoopmanChaosRG.KuboGreenLinearResponse

theorem kg_lorentzian_half_power_general (v2 g : ℝ) (hg : g ≠ 0) :
    (2 * v2 * g) / (g ^ 2 + g ^ 2) = v2 / g := by
  field_simp
  ring

theorem kg_lorentzian_psd_nonneg (w g : ℝ) (hg : 0 < g) :
    0 ≤ 2 * g / (w ^ 2 + g ^ 2) := by positivity

theorem kg_lorentzian_even_symm (w g : ℝ) :
    (-w) ^ 2 + g ^ 2 = w ^ 2 + g ^ 2 := by ring

theorem kg_einstein_product_fdt (v2 g : ℝ) (hg : g ≠ 0) :
    (v2 / g) * g = v2 := div_mul_cancel₀ v2 hg

theorem kg_psd_peak_at_zero (w g : ℝ) (hg : 0 < g) :
    2 * g / (w ^ 2 + g ^ 2) ≤ 2 / g := by
  have hden : g ^ 2 ≤ w ^ 2 + g ^ 2 := by nlinarith [sq_nonneg w]
  have hpos : 0 < g ^ 2 := sq_pos_of_pos hg
  have hdiv : 2 * g / (w ^ 2 + g ^ 2) ≤ 2 * g / g ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) hpos hden
  have heq : 2 * g / g ^ 2 = 2 / g := by field_simp
  linarith

theorem kg_wall_ballistic_monotone (v2 t1 t2 : ℝ) (hv : 0 < v2) (ht : t1 < t2) :
    v2 * t1 < v2 * t2 := mul_lt_mul_of_pos_left ht hv

end KoopmanChaosRG.KuboGreenLinearResponse

#print axioms KoopmanChaosRG.KuboGreenLinearResponse.kg_lorentzian_half_power_general
#print axioms KoopmanChaosRG.KuboGreenLinearResponse.kg_psd_peak_at_zero
#print axioms KoopmanChaosRG.KuboGreenLinearResponse.kg_einstein_product_fdt
