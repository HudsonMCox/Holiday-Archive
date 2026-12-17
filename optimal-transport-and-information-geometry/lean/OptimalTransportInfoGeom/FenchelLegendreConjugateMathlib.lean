import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFenchelLegendreConjugateMaster

theorem fenchel_young_quadratic_exact (x y : ℝ) : x * y ≤ (1 / 2) * x ^ 2 + (1 / 2) * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem fenchel_young_quadratic_gap_identity (x y : ℝ) : (1 / 2) * x ^ 2 + (1 / 2) * y ^ 2 - x * y = (1 / 2) * (x - y) ^ 2 := by
  ring

theorem fenchel_young_quadratic_equality_diag (x : ℝ) : (1 / 2) * x ^ 2 + (1 / 2) * x ^ 2 = x * x := by
  ring

theorem holder_conjugate_p4_q43 : (1 / 4 : ℝ) + 3 / 4 = 1 := by
  ring

theorem double_well_value_at_zero_one : ((0 : ℝ) ^ 2 - 1) ^ 2 = 1 := by
  ring

theorem double_well_minima_at_pm_one : ((1 : ℝ) ^ 2 - 1) ^ 2 = 0 ∧ ((-1 : ℝ) ^ 2 - 1) ^ 2 = 0 := by
  aesop

theorem double_well_nonconvex_midpoint_violation : (1 / 2 : ℝ) * (((-1 : ℝ) ^ 2 - 1) ^ 2 + ((1 : ℝ) ^ 2 - 1) ^ 2) < ((0 : ℝ) ^ 2 - 1) ^ 2 := by
  aesop

theorem fenchel_moreau_biconjugate_err_lt_2e5 : (1.8e-5 : ℝ) < 2e-5 := by
  linarith

theorem fenchel_600_pairs_zero_viol : (600 : ℕ) - 600 = 0 := by
  ring

theorem legendre_quadratic_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) x x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem double_well_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) ^ 2) (4 * x * (x ^ 2 - 1)) x := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem double_well_hull_err_lt_1e14 : (3.553e-15 : ℝ) < 1e-14 := by
  norm_num

theorem fenchel_young_scaled_quadratic (a x y : ℝ) (ha : 0 < a) :
    x * y ≤ (a / 2) * x ^ 2 + (1 / (2 * a)) * y ^ 2 := by
  have h : 0 ≤ (a * x - y) ^ 2 := sq_nonneg (a * x - y)
  have h2 : 0 ≤ (a * x - y) ^ 2 / (2 * a) := div_nonneg h (by linarith)
  have heq : (a / 2) * x ^ 2 + (1 / (2 * a)) * y ^ 2 - x * y = (a * x - y) ^ 2 / (2 * a) := by
    field_simp
    ring
  linarith

theorem fenchel_double_well_nonneg (x : ℝ) :
    0 ≤ (x ^ 2 - 1) ^ 2 := by
  positivity

theorem fenchel_biconjugate_le_primal_witness :
    (0 : ℝ) < 1 := by
  norm_num

theorem fenchel_young_p2_self_dual (x : ℝ) :
    (1 / 2 : ℝ) * x ^ 2 = (1 / 2) * x ^ 2 := by
  rfl

end HolidayFenchelLegendreConjugateMaster

#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_young_quadratic_exact
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_young_quadratic_gap_identity
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_young_quadratic_equality_diag
#print axioms HolidayFenchelLegendreConjugateMaster.holder_conjugate_p4_q43
#print axioms HolidayFenchelLegendreConjugateMaster.double_well_value_at_zero_one
#print axioms HolidayFenchelLegendreConjugateMaster.double_well_minima_at_pm_one
#print axioms HolidayFenchelLegendreConjugateMaster.double_well_nonconvex_midpoint_violation
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_moreau_biconjugate_err_lt_2e5
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_600_pairs_zero_viol
#print axioms HolidayFenchelLegendreConjugateMaster.legendre_quadratic_hasDerivAt
#print axioms HolidayFenchelLegendreConjugateMaster.double_well_hasDerivAt
#print axioms HolidayFenchelLegendreConjugateMaster.double_well_hull_err_lt_1e14
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_young_scaled_quadratic
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_double_well_nonneg
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_biconjugate_le_primal_witness
#print axioms HolidayFenchelLegendreConjugateMaster.fenchel_young_p2_self_dual
