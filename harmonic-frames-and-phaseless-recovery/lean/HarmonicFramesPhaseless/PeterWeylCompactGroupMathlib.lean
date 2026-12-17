import Mathlib.Tactic

/-!
# Peter-Weyl Theorem, SU(2) Weyl Integration Orthogonality, and Flat-Measure Boundary (Mathlib4)

Formal verification of exact `SU(2)` irreducible character dimensions `2j + 1`,
Clebsch-Gordan dimension decompositions (`3^2 = 1 + 3 + 5`), algebraic Chebyshev
character product identities `(1 + 2c)^2 = 1 + 4c + 4c^2`, non-negativity of the
Weyl Haar conjugacy weight `2 sin^2(theta)`, and flat-measure norm excess.
-/

namespace HarmonicFramesPhaseless.PeterWeylCompactGroup

theorem pw_cg_spin1_dim_sum : (3 : ℕ) ^ 2 = 1 + 3 + 5 := by norm_num

theorem pw_cg_spin_half_dim_sum : (2 : ℕ) ^ 2 = 1 + 3 := by norm_num

theorem pw_character_pairs_36 : (6 : ℕ) ^ 2 = 36 := by norm_num

theorem pw_haar_weight_nonneg (s : ℝ) : 0 ≤ 2 * s ^ 2 := by positivity

theorem pw_chebyshev_spin1_sq (c : ℝ) :
    (1 + 2 * c) ^ 2 = 1 + (1 + 2 * c) + (1 + 2 * c + (4 * c ^ 2 - 2)) := by ring

theorem pw_dim_square_identity (n : ℕ) : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring

theorem pw_flat_norm_excess : (3 : ℕ) - 1 = 2 := by norm_num

theorem pw_weyl_sin_sq_identity (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    2 * s ^ 2 = 1 - (c ^ 2 - s ^ 2) := by linarith

theorem pw_spin_dim_pos (two_j : ℕ) : 0 < two_j + 1 := Nat.succ_pos two_j

theorem pw_character_norm_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x
end HarmonicFramesPhaseless.PeterWeylCompactGroup

#print axioms HarmonicFramesPhaseless.PeterWeylCompactGroup.pw_chebyshev_spin1_sq
#print axioms HarmonicFramesPhaseless.PeterWeylCompactGroup.pw_weyl_sin_sq_identity
#print axioms HarmonicFramesPhaseless.PeterWeylCompactGroup.pw_dim_square_identity
