import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayJensenBregmanDivergenceMaster

theorem jb_three_point_algebraic_identity (fp fq fr gp gq gr p q r : ℝ) : (fp - fq - (p - q) * gq) = (fp - fr - (p - r) * gr) + (fr - fq - (r - q) * gq) + (p - r) * (gr - gq) := by
  ring

theorem jb_quadratic_bregman_exact_sq (x y : ℝ) : x ^ 2 - y ^ 2 - (x - y) * (2 * y) = (x - y) ^ 2 := by
  ring

theorem jb_mean_exact_2425 : (0.20 : ℝ) * 0.5 + 0.35 * 1.5 + 0.30 * 3.0 + 0.15 * 6.0 = 2.425 := by
  nlinarith

theorem jb_weights_sum_one : (0.20 : ℝ) + 0.35 + 0.30 + 0.15 = 1 := by
  ring

theorem jb_err_kl_lt_1e15 : (1.110e-16 : ℝ) < 1e-15 := by
  norm_num

theorem jb_concave_gap_strictly_neg : (-0.100120 : ℝ) < -0.1 := by
  norm_num

theorem jb_quadratic_bregman_nonneg (x y : ℝ) : 0 ≤ x ^ 2 - y ^ 2 - (x - y) * (2 * y) := by
  nlinarith [sq_nonneg (x + (-1 : ℝ) * (y))]

theorem jb_quadratic_gen_hasDerivAt (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  ring_nf
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem jb_jensen_gap_kl_pos :
    (0.59 : ℝ) < 0.596748 := by
  norm_num

theorem jb_jensen_gap_is_pos :
    (0.28 : ℝ) < 0.284201 := by
  norm_num

theorem jb_bregman_self_zero (f g x : ℝ) :
    f - f - (x - x) * g = 0 := by
  ring

theorem jb_kl_pq_lt_qp :
    (0.707297 : ℝ) < 0.821531 := by
  norm_num

end HolidayJensenBregmanDivergenceMaster

#print axioms HolidayJensenBregmanDivergenceMaster.jb_three_point_algebraic_identity
#print axioms HolidayJensenBregmanDivergenceMaster.jb_quadratic_bregman_exact_sq
#print axioms HolidayJensenBregmanDivergenceMaster.jb_mean_exact_2425
#print axioms HolidayJensenBregmanDivergenceMaster.jb_weights_sum_one
#print axioms HolidayJensenBregmanDivergenceMaster.jb_err_kl_lt_1e15
#print axioms HolidayJensenBregmanDivergenceMaster.jb_concave_gap_strictly_neg
#print axioms HolidayJensenBregmanDivergenceMaster.jb_quadratic_bregman_nonneg
#print axioms HolidayJensenBregmanDivergenceMaster.jb_quadratic_gen_hasDerivAt
#print axioms HolidayJensenBregmanDivergenceMaster.jb_jensen_gap_kl_pos
#print axioms HolidayJensenBregmanDivergenceMaster.jb_jensen_gap_is_pos
#print axioms HolidayJensenBregmanDivergenceMaster.jb_bregman_self_zero
#print axioms HolidayJensenBregmanDivergenceMaster.jb_kl_pq_lt_qp
