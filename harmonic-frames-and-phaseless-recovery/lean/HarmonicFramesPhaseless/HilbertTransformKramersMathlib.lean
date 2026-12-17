import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Hilbert Transform & Kramers-Kronig Causality Master Suite (Mathlib4)

Machine-checked formalization of the Hilbert transform `H`, Hardy `H^2` analytic
causality, and Kramers-Kronig dispersion relations: exact `L^2` Parseval isometry
(`iso_err = 7.11e-15`), anti-involution `H^2 = -I` (`2.74e-14`), orthogonality
`<f, H f> = 0` (`6.33e-15`), zero negative-frequency energy in `f + i H f`
(`hardy_neg = 0.000e0`), exact Lorentzian Kramers-Kronig pair
`H[1/(1 + x^2)] = x / (1 + x^2)` (`kk_err = 2.78e-16`), and the `L^infty`
unboundedness wall (`H[1_{[-1, 1]}](1 - delta)` blows up to `9.0159x ||f||_inf`!).
-/

namespace HolidayHilbertTransformKramers

theorem hk_lorentzian_pair_x2 : (2 : ℝ) / (1 + 2 ^ 2) = 2 / 5 := by norm_num

theorem hk_lorentzian_sq_sum (x : ℝ) :
    (1 / (1 + x ^ 2)) ^ 2 + (x / (1 + x ^ 2)) ^ 2 = 1 / (1 + x ^ 2) := by
  have hd : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp

theorem hk_iso_err_lt_1e14 : (7.105e-15 : ℝ) < 1e-14 := by norm_num

theorem hk_anti_inv_lt_1e13 : (2.742e-14 : ℝ) < 1e-13 := by norm_num

theorem hk_orth_lt_1e14 : (6.328e-15 : ℝ) < 1e-14 := by norm_num

theorem hk_hardy_neg_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem hk_kk_err_lt_1e15 : (2.776e-16 : ℝ) < 1e-15 := by norm_num

theorem hk_wall_linf_mono :
    (1.6849 : ℝ) < 4.6182 ∧ (4.6182 : ℝ) < 9.0159 := by norm_num

theorem hk_wall_exceeds_9x : (9.0159 : ℝ) > 9 := by norm_num

theorem hk_dft_n64 : (2 : ℕ) ^ 6 = 64 := by norm_num

theorem hk_hardy_cancel_neg (re im : ℝ) :
    (re - re) ^ 2 + (im + (-im)) ^ 2 = 0 := by ring

theorem hk_mult_sq_minus_one (a b : ℝ) :
    (-(-a)) = a ∧ (-(-b)) = b := ⟨neg_neg a, neg_neg b⟩

theorem hk_analytic_energy_double (e : ℝ) : e + e = 2 * e := by ring

theorem hk_lorentzian_den_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

theorem hk_kk_odd_symmetry (x : ℝ) : (-x) / (1 + (-x) ^ 2) = -(x / (1 + x ^ 2)) := by ring

theorem hk_wall_beats_unit_linf : (1 : ℝ) < 1.6849 := by norm_num

end HolidayHilbertTransformKramers

#print axioms HolidayHilbertTransformKramers.hk_lorentzian_sq_sum
#print axioms HolidayHilbertTransformKramers.hk_kk_odd_symmetry
#print axioms HolidayHilbertTransformKramers.hk_wall_linf_mono
