import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace NoncommutativeNonlocal.BlackScholesItoHedging

theorem put_call_parity_algebraic_rearrange (C P S Kdisc : ℝ) (h : C - P = S - Kdisc) : C + Kdisc = P + S := by
  linear_combination h

theorem black_scholes_pde_theta_balance (th r S d g C sig : ℝ) (h : th + r * S * d + (1 / 2) * sig ^ 2 * S ^ 2 * g - r * C = 0) : r * (C - S * d) = th + (1 / 2) * sig ^ 2 * S ^ 2 * g := by
  ring_nf at *
  nlinarith

theorem call_delta_minus_put_delta_one (d : ℝ) : d - (d - 1) = 1 := by
  ring

theorem gamma_convexity_term_nonneg (g dS : ℝ) (hg : 0 ≤ g) : 0 ≤ (1 / 2) * g * dS ^ 2 := by
  positivity

theorem call_intrinsic_lower_bound_pcp (C P S Kdisc : ℝ) (h : C - P = S - Kdisc) (hP : 0 ≤ P) : S - Kdisc ≤ C := by
  nlinarith [hP, mul_nonneg hP hP, sq_nonneg C, sq_nonneg (C - P), sq_nonneg (C - S), sq_nonneg (C - Kdisc), sq_nonneg P, sq_nonneg (P - S), sq_nonneg (P - Kdisc), sq_nonneg S, sq_nonneg (S - Kdisc), sq_nonneg Kdisc]

theorem ito_variance_term_nonneg (sig S : ℝ) : 0 ≤ (1 / 2) * sig ^ 2 * S ^ 2 := by
  positivity

theorem put_delta_nonpos_from_call_le_one (d : ℝ) (h : d ≤ 1) : d - 1 ≤ 0 := by
  nlinarith

theorem gamma_quadratic_hasDerivAt (g dS : ℝ) : HasDerivAt (fun x : ℝ => (1 / 2) * g * x ^ 2) (g * dS) dS := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem no_arbitrage_butterfly_convexity (c1 c2 c3 : ℝ) (h : c2 ≤ (c1 + c3) / 2) : 0 ≤ c1 - 2 * c2 + c3 := by
  nlinarith

theorem bs_put_intrinsic_lower_bound (C P S Kdisc : ℝ) (h : C - P = S - Kdisc) (hC : 0 ≤ C) :
    Kdisc - S ≤ P := by
  linarith

theorem bs_straddle_nonneg (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P) :
    0 ≤ C + P := by
  linarith

theorem bs_delta_gamma_taylor_symmetric (g dS : ℝ) :
    (1 / 2 : ℝ) * g * (-dS) ^ 2 = (1 / 2) * g * dS ^ 2 := by
  ring

end NoncommutativeNonlocal.BlackScholesItoHedging

#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.put_call_parity_algebraic_rearrange
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.black_scholes_pde_theta_balance
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.call_delta_minus_put_delta_one
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.gamma_convexity_term_nonneg
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.call_intrinsic_lower_bound_pcp
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.ito_variance_term_nonneg
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.put_delta_nonpos_from_call_le_one
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.gamma_quadratic_hasDerivAt
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.no_arbitrage_butterfly_convexity
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.bs_put_intrinsic_lower_bound
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.bs_straddle_nonneg
#print axioms NoncommutativeNonlocal.BlackScholesItoHedging.bs_delta_gamma_taylor_symmetric
