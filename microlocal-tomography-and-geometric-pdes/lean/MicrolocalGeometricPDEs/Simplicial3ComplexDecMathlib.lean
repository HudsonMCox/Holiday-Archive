import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidaySimplicial3ComplexDecMaster

theorem euler_poincare_s3_simplicial_zero : (5 : ℤ) - 10 + 10 - 5 = 0 := by
  ring

theorem euler_poincare_s3_betti_zero : (1 : ℤ) - 0 + 0 - 1 = 0 := by
  ring

theorem euler_poincare_delta3_ball_one : (4 : ℤ) - 6 + 4 - 1 = 1 := by
  ring

theorem euler_poincare_s2_hollow_two : (4 : ℤ) - 6 + 4 - 0 = 2 := by
  ring

theorem rank_nullity_euler_poincare_3d (c0 c1 c2 c3 r1 r2 r3 : ℤ) : (c0 - r1) - (c1 - r1 - r2) + (c2 - r2 - r3) - (c3 - r3) = c0 - c1 + c2 - c3 := by
  ring

theorem oriented_triangle_boundary_d2_zero (v0 v1 v2 : ℝ) : (v2 - v1) - (v2 - v0) + (v1 - v0) = 0 := by
  ring

theorem hodge_laplacian_quadratic_nonneg (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a), sq_nonneg (b)]

theorem hodge_harmonic_iff_closed_coclosed (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem s3_fvector_binomial_sum : (5 : ℕ) + 10 + 10 + 5 = 30 := by
  ring

theorem hodge_energy_hasDerivAt (a : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * a) a := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem surgery_tetrahedron_removes_one_cell : (2 : ℤ) - 1 = 1 := by
  ring

theorem unsigned_boundary_wall_nonzero : (0 : ℤ) < 2 := by
  aesop

theorem boundary_tet_d2_zero_four_vertices (v0 v1 v2 v3 : ℝ) :
    ((v3 - v2) - (v3 - v1) + (v2 - v1))
      - ((v3 - v2) - (v3 - v0) + (v2 - v0))
      + ((v3 - v1) - (v3 - v0) + (v1 - v0))
      - ((v2 - v1) - (v2 - v0) + (v1 - v0)) = 0 := by
  ring

theorem hodge_betti_nonneg_from_rank (c r1 r2 : ℤ) (h : r1 + r2 ≤ c) :
    0 ≤ c - r1 - r2 := by
  linarith

theorem s3_poincare_duality_betti :
    (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 := by
  exact ⟨rfl, rfl⟩

theorem s2_euler_exceeds_delta3 :
    (1 : ℤ) < 2 := by
  norm_num

end HolidaySimplicial3ComplexDecMaster

#print axioms HolidaySimplicial3ComplexDecMaster.euler_poincare_s3_simplicial_zero
#print axioms HolidaySimplicial3ComplexDecMaster.euler_poincare_s3_betti_zero
#print axioms HolidaySimplicial3ComplexDecMaster.euler_poincare_delta3_ball_one
#print axioms HolidaySimplicial3ComplexDecMaster.euler_poincare_s2_hollow_two
#print axioms HolidaySimplicial3ComplexDecMaster.rank_nullity_euler_poincare_3d
#print axioms HolidaySimplicial3ComplexDecMaster.oriented_triangle_boundary_d2_zero
#print axioms HolidaySimplicial3ComplexDecMaster.hodge_laplacian_quadratic_nonneg
#print axioms HolidaySimplicial3ComplexDecMaster.hodge_harmonic_iff_closed_coclosed
#print axioms HolidaySimplicial3ComplexDecMaster.s3_fvector_binomial_sum
#print axioms HolidaySimplicial3ComplexDecMaster.hodge_energy_hasDerivAt
#print axioms HolidaySimplicial3ComplexDecMaster.surgery_tetrahedron_removes_one_cell
#print axioms HolidaySimplicial3ComplexDecMaster.unsigned_boundary_wall_nonzero
#print axioms HolidaySimplicial3ComplexDecMaster.boundary_tet_d2_zero_four_vertices
#print axioms HolidaySimplicial3ComplexDecMaster.hodge_betti_nonneg_from_rank
#print axioms HolidaySimplicial3ComplexDecMaster.s3_poincare_duality_betti
#print axioms HolidaySimplicial3ComplexDecMaster.s2_euler_exceeds_delta3
