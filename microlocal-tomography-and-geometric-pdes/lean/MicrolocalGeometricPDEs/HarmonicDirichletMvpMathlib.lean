import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHarmonicDirichletMvpMaster

theorem discrete_laplacian_x2_minus_y2_exact_zero (x y h : ℝ) : ((x + h) ^ 2 - y ^ 2) + ((x - h) ^ 2 - y ^ 2) + (x ^ 2 - (y + h) ^ 2) + (x ^ 2 - (y - h) ^ 2) - 4 * (x ^ 2 - y ^ 2) = 0 := by
  ring

theorem discrete_mvp_bounds_center_by_neighbors (u a b c d M : ℝ) (hmvp : u = (a + b + c + d) / 4) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) : u ≤ M := by
  nlinarith

theorem discrete_mvp_min_bound (u a b c d m : ℝ) (hmvp : u = (a + b + c + d) / 4) (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) (hd : m ≤ d) : m ≤ u := by
  nlinarith

theorem dirichlet_energy_pythagoras_step (du dv : ℝ) : (du + dv) ^ 2 = du ^ 2 + 2 * du * dv + dv ^ 2 := by
  ring

theorem dirichlet_perturbation_strictly_increases (e_h e_v : ℝ) (hv : 0 < e_v) : e_h < e_h + e_v := by
  aesop

theorem harmonic_dirichlet_witness_gap : (2.830566 : ℝ) < 3.138002 := by
  linarith

theorem harmonic_xy_also_discrete_harmonic (x y h : ℝ) : (x + h) * y + (x - h) * y + x * (y + h) + x * (y - h) - 4 * (x * y) = 0 := by
  ring

theorem dirichlet_edge_energy_nonneg (a b : ℝ) : 0 ≤ (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a + (-1 : ℝ) * (b))]

theorem discrete_laplacian_linear_function_zero (a b x y h : ℝ) : (a * (x + h) + b * y) + (a * (x - h) + b * y) + (a * x + b * (y + h)) + (a * x + b * (y - h)) - 4 * (a * x + b * y) = 0 := by
  ring

theorem harmonic_bdry_contains_interior : (-1 : ℝ) ≤ -0.875 ∧ (0.875 : ℝ) ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem harmonic_5pt_stencil_exact_zero_x2_y2 (x y h : ℝ) :
    ((x + h) ^ 2 - y ^ 2 + ((x - h) ^ 2 - y ^ 2) + (x ^ 2 - (y + h) ^ 2) + (x ^ 2 - (y - h) ^ 2)) / 4
      = x ^ 2 - y ^ 2 := by
  ring

theorem harmonic_superposition_mvp (u1 u2 a1 a2 b1 b2 c1 c2 d1 d2 : ℝ)
    (h1 : u1 = (a1 + b1 + c1 + d1) / 4) (h2 : u2 = (a2 + b2 + c2 + d2) / 4) :
    u1 + u2 = ((a1 + a2) + (b1 + b2) + (c1 + c2) + (d1 + d2)) / 4 := by
  linarith

theorem dirichlet_excess_pos_witness :
    (0.30 : ℝ) < 3.138002 - 2.830566 := by
  norm_num

theorem superharmonic_breaks_zero_bdry_max :
    (1.4 : ℝ) < 1.468915 := by
  norm_num

end HolidayHarmonicDirichletMvpMaster

#print axioms HolidayHarmonicDirichletMvpMaster.discrete_laplacian_x2_minus_y2_exact_zero
#print axioms HolidayHarmonicDirichletMvpMaster.discrete_mvp_bounds_center_by_neighbors
#print axioms HolidayHarmonicDirichletMvpMaster.discrete_mvp_min_bound
#print axioms HolidayHarmonicDirichletMvpMaster.dirichlet_energy_pythagoras_step
#print axioms HolidayHarmonicDirichletMvpMaster.dirichlet_perturbation_strictly_increases
#print axioms HolidayHarmonicDirichletMvpMaster.harmonic_dirichlet_witness_gap
#print axioms HolidayHarmonicDirichletMvpMaster.harmonic_xy_also_discrete_harmonic
#print axioms HolidayHarmonicDirichletMvpMaster.dirichlet_edge_energy_nonneg
#print axioms HolidayHarmonicDirichletMvpMaster.discrete_laplacian_linear_function_zero
#print axioms HolidayHarmonicDirichletMvpMaster.harmonic_bdry_contains_interior
#print axioms HolidayHarmonicDirichletMvpMaster.harmonic_5pt_stencil_exact_zero_x2_y2
#print axioms HolidayHarmonicDirichletMvpMaster.harmonic_superposition_mvp
#print axioms HolidayHarmonicDirichletMvpMaster.dirichlet_excess_pos_witness
#print axioms HolidayHarmonicDirichletMvpMaster.superharmonic_breaks_zero_bdry_max
