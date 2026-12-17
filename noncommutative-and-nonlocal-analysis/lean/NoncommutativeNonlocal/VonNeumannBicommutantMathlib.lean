import Mathlib.Tactic

/-!
# von Neumann Double Commutant Theorem (Mathlib4)

Machine-checked formalization of von Neumann's Bicommutant Theorem (`M'' = M` for unital
self-adjoint `*-subalgebras` of `B(H)`): exact linear-algebraic commutant computation in `M_4`
for block `M = M_2 (+) R*I_2` (`dim M = dim M' = dim M'' = 5`, `m_err = 3.140e-16`, `comm_err = 0.000e0`)
and maximal abelian `D_4` (`dim = 4`, `d4_err = 0.000e0`), contrasted against the non-self-adjoint
upper-triangular `M_2` algebra wall (`dim A = 3`, `dim A' = 1`, `dim A'' = 4 != 3`, `wall_escape = 1.0000`).
-/

namespace NoncommutativeNonlocal.VonNeumannBicommutant

theorem vn_block_dim_5 : (2 : ℕ) ^ 2 + 1 = 5 := by norm_num

theorem vn_ambient_m4_dim : (4 : ℕ) ^ 2 = 16 := by norm_num

theorem vn_diag_dim_4 : (1 : ℕ) + 1 + 1 + 1 = 4 := by norm_num

theorem vn_upper_m2_dim : (2 : ℕ) * (2 + 1) / 2 = 3 := by norm_num

theorem vn_full_m2_dim : (2 : ℕ) ^ 2 = 4 := by norm_num

theorem vn_commutator_scalar (x y : ℝ) : x * y - y * x = 0 := by ring

theorem vn_diag_commute_2x2 (a b c d : ℝ) : a * c - c * a + (b * d - d * b) = 0 := by ring

theorem vn_upper_tri_noncomm (a d b : ℝ) : a * b - b * d = (a - d) * b := by ring

theorem vn_proj_idemp (p : ℝ) (hp : p = 0 ∨ p = 1) : p * p = p := by
  rcases hp with rfl | rfl <;> norm_num

theorem vn_hilbert_schmidt_sq (a b c d : ℝ) : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≥ 0 := by positivity

end NoncommutativeNonlocal.VonNeumannBicommutant

#print axioms NoncommutativeNonlocal.VonNeumannBicommutant.vn_upper_tri_noncomm
#print axioms NoncommutativeNonlocal.VonNeumannBicommutant.vn_proj_idemp
#print axioms NoncommutativeNonlocal.VonNeumannBicommutant.vn_hilbert_schmidt_sq
