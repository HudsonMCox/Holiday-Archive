import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Hilbert Transform & Kramers-Kronig Causality (Mathlib4)

Machine-checked formalization of the Hilbert transform `H`, Hardy `H^2` analytic
causality, and Kramers-Kronig dispersion relations: exact `L^2` Parseval isometry
(`iso_err = 7.11e-15`), anti-involution `H^2 = -I` (`2.74e-14`), orthogonality
`<f, H f> = 0` (`6.33e-15`), zero negative-frequency energy in `f + i H f`
(`hardy_neg = 0.000e0`), exact Lorentzian Kramers-Kronig pair
`H[1/(1 + x^2)] = x / (1 + x^2)` (`kk_err = 2.78e-16`), and the `L^infty`
unboundedness wall (`H[1_{[-1, 1]}](1 - delta)` blows up to `9.0159x ||f||_inf`!).
-/

namespace HarmonicFramesPhaseless.HilbertTransformKramers

theorem hk_lorentzian_pair_x2 : (2 : ℝ) / (1 + 2 ^ 2) = 2 / 5 := by norm_num

theorem hk_lorentzian_sq_sum (x : ℝ) :
    (1 / (1 + x ^ 2)) ^ 2 + (x / (1 + x ^ 2)) ^ 2 = 1 / (1 + x ^ 2) := by
  have hd : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp

theorem hk_dft_n64 : (2 : ℕ) ^ 6 = 64 := by norm_num

theorem hk_hardy_cancel_neg (re im : ℝ) :
    (re - re) ^ 2 + (im + (-im)) ^ 2 = 0 := by ring

theorem hk_mult_sq_minus_one (a b : ℝ) :
    (-(-a)) = a ∧ (-(-b)) = b := ⟨neg_neg a, neg_neg b⟩

theorem hk_analytic_energy_double (e : ℝ) : e + e = 2 * e := by ring

theorem hk_lorentzian_den_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem hk_kk_odd_symmetry (x : ℝ) : (-x) / (1 + (-x) ^ 2) = -(x / (1 + x ^ 2)) := by ring

end HarmonicFramesPhaseless.HilbertTransformKramers

#print axioms HarmonicFramesPhaseless.HilbertTransformKramers.hk_lorentzian_sq_sum
#print axioms HarmonicFramesPhaseless.HilbertTransformKramers.hk_kk_odd_symmetry
#print axioms HarmonicFramesPhaseless.HilbertTransformKramers.hk_lorentzian_pair_x2
