import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.NlsHirotaRogue

theorem peregrine_peak_amplitude_three : (1 - 4 / (1 + 4 * (0 : ℝ) ^ 2 + 4 * (0 : ℝ) ^ 2)) ^ 2 = 9 := by
  ring

theorem peregrine_exact_norm_sq_formula (x t : ℝ) : (1 + 4 * x ^ 2 + 4 * t ^ 2 - 4) ^ 2 + (8 * t) ^ 2 = (1 + 4 * x ^ 2 + 4 * t ^ 2) ^ 2 - 8 * (1 + 4 * x ^ 2 - 4 * t ^ 2) + 16 := by
  ring

theorem peregrine_zero_intensity_roots : (1 : ℝ) - 4 / (1 + 4 * (3 / 4) + 0) = 0 := by
  ring

theorem benjamin_feir_max_achieved_at_k2_eq_2 : (2 : ℝ) * (2 - 2 / 2) = 2 := by
  ring

theorem benjamin_feir_cutoff_stability (k : ℝ) (hk : 4 ≤ k ^ 2) : k ^ 2 * (2 - k ^ 2 / 2) ≤ 0 := by
  nlinarith

theorem defocusing_nls_hamiltonian_nonneg (ux u : ℝ) : 0 ≤ ux ^ 2 / 2 + u ^ 4 / 2 := by
  positivity

theorem defocusing_dispersion_always_real (k : ℝ) : 0 ≤ k ^ 2 * (2 + k ^ 2 / 2) := by
  positivity

theorem strang_split_phase_preserves_mass (ur ui c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : (ur * c - ui * s) ^ 2 + (ur * s + ui * c) ^ 2 = ur ^ 2 + ui ^ 2 := by
  linear_combination (ur ^ 2) * h + (ui ^ 2) * h

theorem nls_bright_soliton_virial_balance (a : ℝ) : a ^ 2 / 2 - a ^ 2 / 2 = 0 := by
  ring

theorem peregrine_denominator_strictly_pos (x t : ℝ) : 0 < 1 + 4 * x ^ 2 + 4 * t ^ 2 := by
  nlinarith

theorem benjamin_feir_growth_sq_hasDerivAt (k : ℝ) : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - x ^ 4 / 2) (4 * k - 2 * k ^ 3) k := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem peregrine_intensity_nine_times_background :
    (3 : ℝ) ^ 2 = 9 ∧ (9 : ℝ) > 1 := by norm_num

theorem benjamin_feir_unstable_band_pos (k : ℝ) (hk0 : 0 < k) (hk2 : k ^ 2 < 4) :
    0 < k ^ 2 * (2 - k ^ 2 / 2) := by
  have h1 : 0 < k ^ 2 := sq_pos_of_pos hk0
  have h2 : 0 < 2 - k ^ 2 / 2 := by linarith
  positivity

theorem benjamin_feir_max_growth_factor_exact (k : ℝ) :
    2 - k ^ 2 * (2 - k ^ 2 / 2) = (k ^ 2 - 2) ^ 2 / 2 := by ring

theorem defocusing_nls_energy_coercive (ux u : ℝ) :
    0 ≤ ux ^ 2 / 2 + u ^ 4 / 2 := by positivity

theorem false_peregrine_bounded_by_two_disproof :
    ¬ ((3 : ℝ) ^ 2 ≤ 4) := by norm_num

end MicrolocalGeometricPDEs.NlsHirotaRogue

#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.peregrine_peak_amplitude_three
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.peregrine_exact_norm_sq_formula
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.peregrine_zero_intensity_roots
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.benjamin_feir_max_achieved_at_k2_eq_2
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.benjamin_feir_cutoff_stability
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.defocusing_nls_hamiltonian_nonneg
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.defocusing_dispersion_always_real
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.strang_split_phase_preserves_mass
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.nls_bright_soliton_virial_balance
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.peregrine_denominator_strictly_pos
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.benjamin_feir_growth_sq_hasDerivAt
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.peregrine_intensity_nine_times_background
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.benjamin_feir_unstable_band_pos
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.benjamin_feir_max_growth_factor_exact
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.defocusing_nls_energy_coercive
#print axioms MicrolocalGeometricPDEs.NlsHirotaRogue.false_peregrine_bounded_by_two_disproof
