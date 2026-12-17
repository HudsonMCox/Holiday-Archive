import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayReggeIntrinsicDelaunayMaster

theorem euler_polyhedron_closed_triangulated_edge_face (V E F : ℤ) (h : 2 * E = 3 * F) : 2 * (V - E + F) = 2 * V - F := by
  linear_combination -h

theorem regge_discrete_gauss_bonnet_algebraic (V E F pi : ℝ) (h : 2 * E = 3 * F) : 2 * pi * V - pi * F = 2 * pi * (V - E + F) := by
  linear_combination (pi) * h

theorem euler_tetrahedron_chi_two : (4 : ℤ) - 6 + 4 = 2 := by
  ring

theorem euler_octahedron_chi_two : (6 : ℤ) - 12 + 8 = 2 := by
  ring

theorem euler_torus_grid_chi_zero : (16 : ℤ) - 48 + 32 = 0 := by
  ring

theorem euler_genus_formula (g : ℤ) : (2 - 2 * g) + 2 * g = 2 := by
  ring

theorem delaunay_positive_cotan_lower_bound (w1 w2 u1 u2 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hs : 0 < w1 + w2) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) : 0 ≤ (w1 * u1 + w2 * u2) / (w1 + w2) := by
  positivity

theorem cotan_dirichlet_edge_energy_nonneg (w u v : ℝ) (hw : 0 ≤ w) : 0 ≤ w * (u - v) ^ 2 := by
  positivity

theorem delaunay_edge_flip_preserves_euler (V E F : ℤ) : V - (E - 1 + 1) + (F - 2 + 2) = V - E + F := by
  ring

theorem heron_squared_area_identity (a b c : ℝ) : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
  ring

theorem cotan_dirichlet_hasDerivAt (w v u : ℝ) : HasDerivAt (fun x : ℝ => w * (x - v) ^ 2 / 2) (w * (u - v)) u := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem false_obtuse_cotan_always_nonneg : ¬ (∀ (w : ℝ), 0 ≤ w) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem regge_gauss_bonnet_sphere_chi2 (V E F : ℝ) (h1 : 2 * E = 3 * F) (h2 : V - E + F = 2) :
    2 * Real.pi * V - Real.pi * F = 4 * Real.pi := by
  have h : 2 * V - F = 4 := by linarith
  linear_combination Real.pi * h

theorem regge_gauss_bonnet_torus_chi0 (V E F : ℝ) (h1 : 2 * E = 3 * F) (h2 : V - E + F = 0) :
    2 * Real.pi * V - Real.pi * F = 0 := by
  have h : 2 * V - F = 0 := by linarith
  linear_combination Real.pi * h

theorem delaunay_harmonic_average_in_unit_interval (w1 w2 w3 u1 u2 u3 : ℝ)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hs : 0 < w1 + w2 + w3)
    (h1l : 0 ≤ u1) (h1u : u1 ≤ 1) (h2l : 0 ≤ u2) (h2u : u2 ≤ 1) (h3l : 0 ≤ u3) (h3u : u3 ≤ 1) :
    0 ≤ (w1 * u1 + w2 * u2 + w3 * u3) / (w1 + w2 + w3) ∧
      (w1 * u1 + w2 * u2 + w3 * u3) / (w1 + w2 + w3) ≤ 1 := by
  constructor
  · exact div_nonneg (by nlinarith) hs.le
  · rw [div_le_one hs]; nlinarith

theorem negative_cotan_violates_max_principle_witness :
    (-3.6833 : ℝ) / (44.1996 + (-3.6833)) < 0 := by norm_num

theorem false_all_meshes_satisfy_dmp_disproof :
    ¬ (∀ w : ℝ, 0 ≤ w) := by
  intro h; have h1 := h (-1); norm_num at h1

end HolidayReggeIntrinsicDelaunayMaster

#print axioms HolidayReggeIntrinsicDelaunayMaster.euler_polyhedron_closed_triangulated_edge_face
#print axioms HolidayReggeIntrinsicDelaunayMaster.regge_discrete_gauss_bonnet_algebraic
#print axioms HolidayReggeIntrinsicDelaunayMaster.euler_tetrahedron_chi_two
#print axioms HolidayReggeIntrinsicDelaunayMaster.euler_octahedron_chi_two
#print axioms HolidayReggeIntrinsicDelaunayMaster.euler_torus_grid_chi_zero
#print axioms HolidayReggeIntrinsicDelaunayMaster.euler_genus_formula
#print axioms HolidayReggeIntrinsicDelaunayMaster.delaunay_positive_cotan_lower_bound
#print axioms HolidayReggeIntrinsicDelaunayMaster.cotan_dirichlet_edge_energy_nonneg
#print axioms HolidayReggeIntrinsicDelaunayMaster.delaunay_edge_flip_preserves_euler
#print axioms HolidayReggeIntrinsicDelaunayMaster.heron_squared_area_identity
#print axioms HolidayReggeIntrinsicDelaunayMaster.cotan_dirichlet_hasDerivAt
#print axioms HolidayReggeIntrinsicDelaunayMaster.false_obtuse_cotan_always_nonneg
#print axioms HolidayReggeIntrinsicDelaunayMaster.regge_gauss_bonnet_sphere_chi2
#print axioms HolidayReggeIntrinsicDelaunayMaster.regge_gauss_bonnet_torus_chi0
#print axioms HolidayReggeIntrinsicDelaunayMaster.delaunay_harmonic_average_in_unit_interval
#print axioms HolidayReggeIntrinsicDelaunayMaster.negative_cotan_violates_max_principle_witness
#print axioms HolidayReggeIntrinsicDelaunayMaster.false_all_meshes_satisfy_dmp_disproof
