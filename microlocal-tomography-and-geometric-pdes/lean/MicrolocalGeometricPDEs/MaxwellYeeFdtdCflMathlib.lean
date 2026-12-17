import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl

theorem yee_discrete_div_curl_exact_zero (dt e00 e10 e01 e11 : ℝ) : (-dt * (e11 - e10) - (-dt * (e01 - e00))) + (dt * (e11 - e01) - dt * (e10 - e00)) = 0 := by
  ring

theorem cfl_2d_stability_condition_sq (S : ℝ) (h : 2 * S ^ 2 ≤ 1) : 0 ≤ 1 - 2 * S ^ 2 := by
  positivity

theorem maxwell_em_energy_density_nonneg (ez hx hy : ℝ) : 0 ≤ (ez ^ 2 + hx ^ 2 + hy ^ 2) / 2 := by
  positivity

theorem cfl_3d_stricter_than_2d : (1 : ℝ) / 3 < 1 / 2 := by
  norm_num

theorem yee_leapfrog_symplectic_det_one (a : ℝ) : (1 - a ^ 2) * 1 - a * (-a) = 1 := by
  ring

theorem poynting_flux_antisymmetry (ex hy ey hx : ℝ) : (ex * hy - ey * hx) + (ey * hx - ex * hy) = 0 := by
  ring

theorem cfl_amplification_unit_disc_margin (S sx sy : ℝ) (h : S ^ 2 * (sx ^ 2 + sy ^ 2) ≤ 1) : 0 ≤ 1 - S ^ 2 * (sx ^ 2 + sy ^ 2) := by
  positivity

theorem cfl_margin_hasDerivAt (S : ℝ) : HasDerivAt (fun x : ℝ => 1 - 2 * x ^ 2) (-4 * S) S := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem yee_gauss_preservation_step (d0 dd : ℝ) (h0 : d0 = 0) (hd : dd = 0) : d0 + dd = 0 := by
  linear_combination h0 + hd

theorem cfl_2d_exact_threshold_sq :
    2 * (1 / Real.sqrt 2) ^ 2 = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem yee_leapfrog_energy_quadratic_nonneg (ez hx hy : ℝ) :
    0 ≤ ez ^ 2 + hx ^ 2 + hy ^ 2 := by positivity

end MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl

#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.yee_discrete_div_curl_exact_zero
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.cfl_2d_stability_condition_sq
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.maxwell_em_energy_density_nonneg
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.cfl_3d_stricter_than_2d
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.yee_leapfrog_symplectic_det_one
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.poynting_flux_antisymmetry
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.cfl_amplification_unit_disc_margin
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.cfl_margin_hasDerivAt
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.yee_gauss_preservation_step
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.cfl_2d_exact_threshold_sq
#print axioms MicrolocalGeometricPDEs.MaxwellYeeFdtdCfl.yee_leapfrog_energy_quadratic_nonneg
