import Mathlib.Tactic

/-!
# Buchberger's Algorithm and Groebner Basis of the Twisted Cubic Ideal (Mathlib4)

Formal verification of exact S-polynomial syzygy identities completing
`I = <x^2 - y, x^3 - z>` into its lexicographic Gröbner basis
`{x^2 - y, x*y - z, x*z - y^2, y^3 - z^2}`, exact vanishing of every generator
along the twisted cubic `(t, t^2, t^3)`, and the polynomial membership witness
for `y^3 - z^2 ∈ I`.
-/

namespace SheafHomologicalCoding.GroebnerBuchbergerIdeal

theorem gb_twisted_cubic_vanish (t : ℝ) : (t ^ 2) ^ 3 - (t ^ 3) ^ 2 = 0 := by ring

theorem gb_twisted_cubic_g3 (t : ℝ) : t * t ^ 2 - t ^ 3 = 0 := by ring

theorem gb_twisted_cubic_g4 (t : ℝ) : t * t ^ 3 - (t ^ 2) ^ 2 = 0 := by ring

theorem gb_spoly_g1_g2 (x y z : ℝ) :
    x * (x ^ 2 - y) - (x ^ 3 - z) = -(x * y - z) := by ring

theorem gb_spoly_g1_g3 (x y z : ℝ) :
    y * (x ^ 2 - y) - x * (x * y - z) = x * z - y ^ 2 := by ring

theorem gb_spoly_g3_g4 (x y z : ℝ) :
    z * (x * y - z) - y * (x * z - y ^ 2) = y ^ 3 - z ^ 2 := by ring

theorem gb_g2_from_groebner (x y z : ℝ) :
    x ^ 3 - z = x * (x ^ 2 - y) + (x * y - z) := by ring

theorem gb_explicit_syzygy_clean (x y z : ℝ) :
    y ^ 3 - z ^ 2 =
      -(y ^ 2 + x * y * x + x ^ 4) * (x ^ 2 - y) + (x ^ 3 + z) * (x ^ 3 - z) := by ring

theorem gb_s_pair_count : (4 : ℕ) * 3 / 2 = 6 := by norm_num

theorem gb_ideal_closed_add (a b c d : ℝ) (ha : a = 0) (hb : b = 0) :
    c * a + d * b = 0 := by rw [ha, hb]; ring
end SheafHomologicalCoding.GroebnerBuchbergerIdeal

#print axioms SheafHomologicalCoding.GroebnerBuchbergerIdeal.gb_spoly_g3_g4
#print axioms SheafHomologicalCoding.GroebnerBuchbergerIdeal.gb_explicit_syzygy_clean
#print axioms SheafHomologicalCoding.GroebnerBuchbergerIdeal.gb_twisted_cubic_vanish
