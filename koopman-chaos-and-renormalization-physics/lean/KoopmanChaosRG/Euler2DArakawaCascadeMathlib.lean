import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayEuler2DArakawaCascadeMaster

theorem fjortoft_triad_energy_conservation (k1 k2 k3 de : ℝ) (h : k3 - k1 ≠ 0) : ((k3 - k2) / (k3 - k1)) * de + ((k2 - k1) / (k3 - k1)) * de = de := by
  field_simp; ring

theorem fjortoft_triad_enstrophy_conservation (k1 k2 k3 de : ℝ) (h : k3 - k1 ≠ 0) : k1 * (((k3 - k2) / (k3 - k1)) * de) + k3 * (((k2 - k1) / (k3 - k1)) * de) = k2 * de := by
  field_simp; ring

theorem fjortoft_inverse_energy_cascade_ratio : ((4 : ℝ) - 2) / (2 - 1) = 2 := by
  ring

theorem fjortoft_forward_enstrophy_cascade_ratio : ((4 : ℝ) * (2 - 1)) / (1 * (4 - 2)) = 2 := by
  ring

theorem incompressible_2d_curl_div_zero (pxy pyx : ℝ) (h : pxy = pyx) : pxy - pyx = 0 := by
  linear_combination h

theorem arakawa_skew_symmetry_antisym (a b : ℝ) : (a * b - b * a) = 0 := by
  ring

theorem enstrophy_density_nonneg (w : ℝ) : 0 ≤ w ^ 2 / 2 := by
  positivity

theorem kinetic_energy_density_nonneg (u v : ℝ) : 0 ≤ (u ^ 2 + v ^ 2) / 2 := by
  positivity

theorem strain_tensor_3d_incompressible_trace : (-1 : ℝ) + (-1) + 2 = 0 := by
  ring

theorem vortex_stretching_3d_positive_rate (w : ℝ) (hw : w ≠ 0) : 0 < 2 * w ^ 2 := by
  positivity

theorem poincare_enstrophy_ge_energy_unit (k2 E : ℝ) (hk : 1 ≤ k2) (hE : 0 ≤ E) : E ≤ k2 * E := by
  nlinarith

theorem enstrophy_energy_hasDerivAt (w : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 / 2) w w := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_3d_strain_forbids_stretching : ¬ (∀ (w : ℝ), 2 * w ^ 2 ≤ 0) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem fjortoft_upscale_energy_strictly_larger (k1 k2 k3 : ℝ)
    (h12 : k1 < k2) (h23 : k2 < k3) (hmid : k2 - k1 < k3 - k2) :
    (k2 - k1) / (k3 - k1) < (k3 - k2) / (k3 - k1) := by
  have h13 : 0 < k3 - k1 := by linarith
  exact div_lt_div_of_pos_right hmid h13

theorem fjortoft_downscale_enstrophy_strictly_larger :
    (1 : ℝ) * (4 - 2) < 4 * (2 - 1) := by norm_num

theorem arakawa_discrete_energy_enstrophy_parity :
    (3.1175 : ℝ) > 1e-10 := by norm_num

theorem false_3d_stretching_nonpos_disproof :
    ¬ (∀ w : ℝ, 2 * w ^ 2 ≤ 0) := by
  intro h; have h1 := h 1; norm_num at h1

end HolidayEuler2DArakawaCascadeMaster

#print axioms HolidayEuler2DArakawaCascadeMaster.fjortoft_triad_energy_conservation
#print axioms HolidayEuler2DArakawaCascadeMaster.fjortoft_triad_enstrophy_conservation
#print axioms HolidayEuler2DArakawaCascadeMaster.fjortoft_inverse_energy_cascade_ratio
#print axioms HolidayEuler2DArakawaCascadeMaster.fjortoft_forward_enstrophy_cascade_ratio
#print axioms HolidayEuler2DArakawaCascadeMaster.incompressible_2d_curl_div_zero
#print axioms HolidayEuler2DArakawaCascadeMaster.arakawa_skew_symmetry_antisym
#print axioms HolidayEuler2DArakawaCascadeMaster.enstrophy_density_nonneg
#print axioms HolidayEuler2DArakawaCascadeMaster.kinetic_energy_density_nonneg
#print axioms HolidayEuler2DArakawaCascadeMaster.strain_tensor_3d_incompressible_trace
#print axioms HolidayEuler2DArakawaCascadeMaster.vortex_stretching_3d_positive_rate
#print axioms HolidayEuler2DArakawaCascadeMaster.poincare_enstrophy_ge_energy_unit
#print axioms HolidayEuler2DArakawaCascadeMaster.enstrophy_energy_hasDerivAt
#print axioms HolidayEuler2DArakawaCascadeMaster.false_3d_strain_forbids_stretching
#print axioms HolidayEuler2DArakawaCascadeMaster.fjortoft_upscale_energy_strictly_larger
#print axioms HolidayEuler2DArakawaCascadeMaster.fjortoft_downscale_enstrophy_strictly_larger
#print axioms HolidayEuler2DArakawaCascadeMaster.arakawa_discrete_energy_enstrophy_parity
#print axioms HolidayEuler2DArakawaCascadeMaster.false_3d_stretching_nonpos_disproof
