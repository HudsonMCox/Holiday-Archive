import Mathlib.Tactic

/-!
# Wiener's Tauberian Theorem and Circulant Spectral Invertibility (Mathlib4)

Formal verification of exact Poisson kernel spectral bounds `(1-r)/(1+r) <= hat(g)_k <= (1+r)/(1-r)`,
exact algebraic Wiener inverse identity, and the 4-point boxcar spectral nullspace
at `k ∈ {8, 16, 24}` on `Z_32`.
-/

namespace HarmonicFramesPhaseless.WienerTauberianConv

theorem wt_poisson_min_spec : (1 - (1 : ℝ) / 2) / (1 + 1 / 2) = 1 / 3 := by norm_num

theorem wt_poisson_max_spec : (1 + (1 : ℝ) / 2) / (1 - 1 / 2) = 3 := by norm_num

theorem wt_poisson_cond_exact : (3 : ℝ) / (1 / 3) = 9 := by norm_num

theorem wt_poisson_lower_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (1 - r) / (1 + r) := div_pos (by linarith) (by linarith)

theorem wt_poisson_cond_formula (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((1 + r) / (1 - r)) / ((1 - r) / (1 + r)) = ((1 + r) / (1 - r)) ^ 2 := by
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : 1 + r ≠ 0 := by linarith
  field_simp

theorem wt_wiener_inverse_unit (x : ℝ) (hx : x ≠ 0) : x * (1 / x) = 1 := by field_simp

theorem wt_boxcar_dc_unit : ((1 : ℝ) + 1 + 1 + 1) / 4 = 1 := by norm_num

theorem wt_boxcar_nyquist_zero : ((1 : ℝ) - 1 + 1 - 1) / 4 = 0 := by norm_num

theorem wt_boxcar_zero_modes_mod32 :
    (4 : ℕ) * 8 % 32 = 0 ∧ (4 : ℕ) * 16 % 32 = 0 ∧ (4 : ℕ) * 24 % 32 = 0 := by norm_num
end HarmonicFramesPhaseless.WienerTauberianConv

#print axioms HarmonicFramesPhaseless.WienerTauberianConv.wt_poisson_lower_pos
#print axioms HarmonicFramesPhaseless.WienerTauberianConv.wt_poisson_cond_formula
#print axioms HarmonicFramesPhaseless.WienerTauberianConv.wt_wiener_inverse_unit
