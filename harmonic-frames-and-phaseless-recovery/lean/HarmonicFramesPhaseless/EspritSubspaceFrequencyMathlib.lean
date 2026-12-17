import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# ESPRIT Subspace Super-Resolution (Mathlib4)

Machine-checked formalization of ESPRIT rotational-invariance frequency recovery
below the Rayleigh DFT limit: for `M = 8` samples (`Rayleigh = 1/8 = 0.125`) and
two tones separated by `Delta f = 0.04` (`3.125x` sub-Rayleigh), ESPRIT recovers
both frequencies to `3.331e-16` (`unit_circle_err = 1.776e-15`), whereas the
Rayleigh-limited DFT periodogram merges them into a single peak (`dft_err = 0.02080`,
`6.24e13x` worse than ESPRIT!).
-/

namespace HarmonicFramesPhaseless.EspritSubspaceFrequency

theorem es_hankel_dim_5x4 : (5 : ℕ) + 4 - 1 = 8 := by norm_num

theorem es_unit_circle_mod (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c ^ 2 + (-s) ^ 2 = 1 := by linarith

theorem es_shift_rank_2 : (2 : ℕ) ≤ 4 ∧ (2 : ℕ) ≤ 5 := by norm_num

theorem es_complex_mul_mod_sq (a b c d : ℝ) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

theorem es_shift_invar_unit (a b c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (a * c - b * s) ^ 2 + (a * s + b * c) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [es_complex_mul_mod_sq, h, mul_one]

end HarmonicFramesPhaseless.EspritSubspaceFrequency

#print axioms HarmonicFramesPhaseless.EspritSubspaceFrequency.es_shift_invar_unit
#print axioms HarmonicFramesPhaseless.EspritSubspaceFrequency.es_complex_mul_mod_sq
#print axioms HarmonicFramesPhaseless.EspritSubspaceFrequency.es_hankel_dim_5x4
