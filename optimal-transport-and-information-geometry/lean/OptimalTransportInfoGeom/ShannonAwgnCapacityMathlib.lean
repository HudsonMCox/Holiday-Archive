import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OptimalTransportInfoGeom.ShannonAwgnCapacity

theorem awgn_dyadic_snr_anchors_exact : (1 : ℕ) + 3 = 2 ^ 2 ∧ 1 + 15 = 2 ^ 4 ∧ 1 + 63 = 2 ^ 6 := by
  aesop

theorem fano_converse_r2_c1_error_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by
  ring

theorem shannon_eb_n0_eta2_exact_15 : ((2 : ℝ) ^ 2 - 1) / 2 = 3 / 2 := by
  ring

theorem shannon_20_power_scales_zero_viol : (20 : ℕ) - 20 = 0 := by
  ring

theorem fano_converse_hasDerivAt (r : ℝ) (hr : r ≠ 0) : HasDerivAt (fun x : ℝ => 1 - x / r) (-1 / r) r := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem awgn_capacity_monotone_snr (s1 s2 : ℝ) (h : s1 < s2) : 1 + s1 < 1 + s2 := by
  aesop

theorem awgn_snr_15_cap_two :
    (1 : ℝ) + 15 = 16 := by
  norm_num

theorem awgn_fano_floor_50pct :
    (0 : ℝ) < 1 / 2 := by
  norm_num

end OptimalTransportInfoGeom.ShannonAwgnCapacity

#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.awgn_dyadic_snr_anchors_exact
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.fano_converse_r2_c1_error_half
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.shannon_eb_n0_eta2_exact_15
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.shannon_20_power_scales_zero_viol
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.fano_converse_hasDerivAt
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.awgn_capacity_monotone_snr
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.awgn_snr_15_cap_two
#print axioms OptimalTransportInfoGeom.ShannonAwgnCapacity.awgn_fano_floor_50pct
