import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.EllipticCurveHasse

theorem weierstrass_f29_smooth_discriminant : ((-16 : ℤ) * (4 * 2 ^ 3 + 27 * 3 ^ 2)) % 29 ≠ 0 := by
  aesop

theorem weierstrass_secp256k1_disc_nonzero : (4 : ℤ) * 0 ^ 3 + 27 * 7 ^ 2 = 1323 := by
  ring

theorem weierstrass_cuspidal_disc_zero : (4 : ℤ) * 0 ^ 3 + 27 * 0 ^ 2 = 0 := by
  ring

theorem hasse_weil_f29_exact_bound : ((29 + 1 - 36 : ℤ)) ^ 2 ≤ 4 * 29 := by
  nlinarith

theorem hasse_weil_frobenius_char_poly_disc_nonpos (ap p : ℝ) (h : ap ^ 2 ≤ 4 * p) : ap ^ 2 - 4 * p ≤ 0 := by
  nlinarith

theorem ec_chord_line_intersection_vieta (x1 x2 x3 lam : ℝ) (h : x3 = lam ^ 2 - x1 - x2) : x1 + x2 + x3 = lam ^ 2 := by
  linear_combination h

theorem ec_negation_preserves_weierstrass (x y a b : ℝ) (h : y ^ 2 = x ^ 3 + a * x + b) : (-y) ^ 2 = x ^ 3 + a * x + b := by
  linear_combination h

theorem ec_j_invariant_zero_for_secp256k1 (b : ℝ) (hb : b ≠ 0) : 1728 * (4 * (0 : ℝ) ^ 3) / (4 * 0 ^ 3 + 27 * b ^ 2) = 0 := by
  ring

theorem ec_triples_count_f29_exact : (36 : ℕ) ^ 3 = 46656 := by
  ring

theorem ec_slope_commutativity_cleared (x1 y1 x2 y2 : ℝ) (h : x2 - x1 ≠ 0) : (y2 - y1) / (x2 - x1) = (y1 - y2) / (x1 - x2) := by
  grind

theorem hasse_weil_interval_width_pos (p : ℝ) (hp : 0 < p) : 0 < 4 * p := by
  aesop

theorem hasse_weil_secp256k1_p31_check : ((31 + 1 - 32 : ℤ)) ^ 2 ≤ 4 * 31 := by norm_num

theorem ec_doubling_tangent_slope_cleared (x y a : ℝ) (hy : y ≠ 0) :
    (2 * y) * ((3 * x ^ 2 + a) / (2 * y)) = 3 * x ^ 2 + a := by
  field_simp [hy]

theorem ec_weierstrass_discriminant_nonzero_f29 :
    ((4 * (2 : ZMod 29) ^ 3 + 27 * 3 ^ 2) : ZMod 29) ≠ 0 := by decide

theorem false_singular_curve_smooth_disproof :
    ¬ ((4 : ℤ) * 0 ^ 3 + 27 * 0 ^ 2 ≠ 0) := by norm_num

end SheafHomologicalCoding.EllipticCurveHasse

#print axioms SheafHomologicalCoding.EllipticCurveHasse.weierstrass_f29_smooth_discriminant
#print axioms SheafHomologicalCoding.EllipticCurveHasse.weierstrass_secp256k1_disc_nonzero
#print axioms SheafHomologicalCoding.EllipticCurveHasse.weierstrass_cuspidal_disc_zero
#print axioms SheafHomologicalCoding.EllipticCurveHasse.hasse_weil_f29_exact_bound
#print axioms SheafHomologicalCoding.EllipticCurveHasse.hasse_weil_frobenius_char_poly_disc_nonpos
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_chord_line_intersection_vieta
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_negation_preserves_weierstrass
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_j_invariant_zero_for_secp256k1
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_triples_count_f29_exact
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_slope_commutativity_cleared
#print axioms SheafHomologicalCoding.EllipticCurveHasse.hasse_weil_interval_width_pos
#print axioms SheafHomologicalCoding.EllipticCurveHasse.hasse_weil_secp256k1_p31_check
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_doubling_tangent_slope_cleared
#print axioms SheafHomologicalCoding.EllipticCurveHasse.ec_weierstrass_discriminant_nonzero_f29
#print axioms SheafHomologicalCoding.EllipticCurveHasse.false_singular_curve_smooth_disproof
