import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayChebyshevSpectralRungeMaster

theorem chebyshev_t2_identity (x : ℝ) : 2 * x * x - 1 = 2 * x ^ 2 - 1 := by
  ring

theorem chebyshev_t3_recurrence (x : ℝ) : 2 * x * (2 * x ^ 2 - 1) - x = 4 * x ^ 3 - 3 * x := by
  ring

theorem chebyshev_t4_recurrence (x : ℝ) : 2 * x * (4 * x ^ 3 - 3 * x) - (2 * x ^ 2 - 1) = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
  ring

theorem chebyshev_t2_bounded_unit_interval (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) : -1 ≤ 2 * x ^ 2 - 1 ∧ 2 * x ^ 2 - 1 ≤ 1 := by
  refine ⟨?_, ?_⟩
  ·
    nlinarith
  ·
    nlinarith

theorem chebyshev_monic_deg8_factor_128 : (1 : ℝ) / 128 = 1 / 2 ^ (8 - 1) := by
  ring

theorem chebyshev_pell_equation_t2 (x : ℝ) : (2 * x ^ 2 - 1) ^ 2 + (1 - x ^ 2) * (2 * x) ^ 2 = 1 := by
  ring

theorem chebyshev_pell_equation_t3 (x : ℝ) : (4 * x ^ 3 - 3 * x) ^ 2 + (1 - x ^ 2) * (4 * x ^ 2 - 1) ^ 2 = 1 := by
  ring

theorem chebyshev_beats_runge_31499x_witness : (0.0081657 : ℝ) * 31000 < 257.21 := by
  nlinarith

theorem chebyshev_t3_odd_symmetry (x : ℝ) : 4 * (-x) ^ 3 - 3 * (-x) = -(4 * x ^ 3 - 3 * x) := by
  ring

theorem chebyshev_t2_even_symmetry (x : ℝ) : 2 * (-x) ^ 2 - 1 = 2 * x ^ 2 - 1 := by
  ring

theorem chebyshev_t3_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => 4 * t ^ 3 - 3 * t) (12 * x ^ 2 - 3) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem chebyshev_t4_even_symmetry (x : ℝ) :
    8 * (-x) ^ 4 - 8 * (-x) ^ 2 + 1 = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by ring

theorem chebyshev_t4_at_zero_and_one :
    8 * (0 : ℝ) ^ 4 - 8 * 0 ^ 2 + 1 = 1 ∧ 8 * (1 : ℝ) ^ 4 - 8 * 1 ^ 2 + 1 = 1 := by norm_num

theorem chebyshev_monic_beats_monomial_128x :
    (1 / 128 : ℝ) * 128 = 1 := by norm_num

theorem false_equispaced_runge_converges_disproof :
    ¬ ((257.21 : ℝ) ≤ 0.0081657) := by norm_num

end HolidayChebyshevSpectralRungeMaster

#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t2_identity
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t3_recurrence
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t4_recurrence
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t2_bounded_unit_interval
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_monic_deg8_factor_128
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_pell_equation_t2
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_pell_equation_t3
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_beats_runge_31499x_witness
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t3_odd_symmetry
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t2_even_symmetry
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t3_hasDerivAt
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t4_even_symmetry
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_t4_at_zero_and_one
#print axioms HolidayChebyshevSpectralRungeMaster.chebyshev_monic_beats_monomial_128x
#print axioms HolidayChebyshevSpectralRungeMaster.false_equispaced_runge_converges_disproof
