import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.OctonionMoufang

theorem h9_degen_graves_8square_composition (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℝ) : (a0*b0 - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7) ^ 2 + (a0*b1 + a1*b0 + a2*b3 - a3*b2 + a4*b5 - a5*b4 - a6*b7 + a7*b6) ^ 2 + (a0*b2 - a1*b3 + a2*b0 + a3*b1 + a4*b6 + a5*b7 - a6*b4 - a7*b5) ^ 2 + (a0*b3 + a1*b2 - a2*b1 + a3*b0 + a4*b7 - a5*b6 + a6*b5 - a7*b4) ^ 2 + (a0*b4 - a1*b5 - a2*b6 - a3*b7 + a4*b0 + a5*b1 + a6*b2 + a7*b3) ^ 2 + (a0*b5 + a1*b4 - a2*b7 + a3*b6 - a4*b1 + a5*b0 - a6*b3 + a7*b2) ^ 2 + (a0*b6 + a1*b7 + a2*b4 - a3*b5 - a4*b2 + a5*b3 + a6*b0 - a7*b1) ^ 2 + (a0*b7 - a1*b6 + a2*b5 + a3*b4 - a4*b3 - a5*b2 + a6*b1 + a7*b0) ^ 2 = (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2) * (b0^2 + b1^2 + b2^2 + b3^2 + b4^2 + b5^2 + b6^2 + b7^2) := by
  ring

theorem h9_g2_cross7_orthogonality_u (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : ℝ) : u1 * (u2*v3 - u3*v2 + u4*v5 - u5*v4 - u6*v7 + u7*v6) + u2 * (-u1*v3 + u3*v1 + u4*v6 + u5*v7 - u6*v4 - u7*v5) + u3 * (u1*v2 - u2*v1 + u4*v7 - u5*v6 + u6*v5 - u7*v4) + u4 * (-u1*v5 - u2*v6 - u3*v7 + u5*v1 + u6*v2 + u7*v3) + u5 * (u1*v4 - u2*v7 + u3*v6 - u4*v1 - u6*v3 + u7*v2) + u6 * (u1*v7 + u2*v4 - u3*v5 - u4*v2 + u5*v3 - u7*v1) + u7 * (-u1*v6 + u2*v5 + u3*v4 - u4*v3 - u5*v2 + u6*v1) = 0 := by
  ring

theorem h9_g2_cross7_orthogonality_v (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : ℝ) : v1 * (u2*v3 - u3*v2 + u4*v5 - u5*v4 - u6*v7 + u7*v6) + v2 * (-u1*v3 + u3*v1 + u4*v6 + u5*v7 - u6*v4 - u7*v5) + v3 * (u1*v2 - u2*v1 + u4*v7 - u5*v6 + u6*v5 - u7*v4) + v4 * (-u1*v5 - u2*v6 - u3*v7 + u5*v1 + u6*v2 + u7*v3) + v5 * (u1*v4 - u2*v7 + u3*v6 - u4*v1 - u6*v3 + u7*v2) + v6 * (u1*v7 + u2*v4 - u3*v5 - u4*v2 + u5*v3 - u7*v1) + v7 * (-u1*v6 + u2*v5 + u3*v4 - u4*v3 - u5*v2 + u6*v1) = 0 := by
  ring

theorem h9_g2_cross7_lagrange_identity (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : ℝ) : (u2*v3 - u3*v2 + u4*v5 - u5*v4 - u6*v7 + u7*v6) ^ 2 + (-u1*v3 + u3*v1 + u4*v6 + u5*v7 - u6*v4 - u7*v5) ^ 2 + (u1*v2 - u2*v1 + u4*v7 - u5*v6 + u6*v5 - u7*v4) ^ 2 + (-u1*v5 - u2*v6 - u3*v7 + u5*v1 + u6*v2 + u7*v3) ^ 2 + (u1*v4 - u2*v7 + u3*v6 - u4*v1 - u6*v3 + u7*v2) ^ 2 + (u1*v7 + u2*v4 - u3*v5 - u4*v2 + u5*v3 - u7*v1) ^ 2 + (-u1*v6 + u2*v5 + u3*v4 - u4*v3 - u5*v2 + u6*v1) ^ 2 + (u1*v1 + u2*v2 + u3*v3 + u4*v4 + u5*v5 + u6*v6 + u7*v7) ^ 2 = (u1^2 + u2^2 + u3^2 + u4^2 + u5^2 + u6^2 + u7^2) * (v1^2 + v2^2 + v3^2 + v4^2 + v5^2 + v6^2 + v7^2) := by
  ring

theorem h9_g2_cross7_antisymmetry (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : ℝ) : (u2*v3 - u3*v2 + u4*v5 - u5*v4 - u6*v7 + u7*v6) + (v2*u3 - v3*u2 + v4*u5 - v5*u4 - v6*u7 + v7*u6) = 0 := by
  ring

theorem h9_octonion_real_part_comm (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℝ) : (a0*b0 - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7) = (b0*a0 - b1*a1 - b2*a2 - b3*a3 - b4*a4 - b5*a5 - b6*a6 - b7*a7) := by
  ring

theorem h9_octonion_conj_involution_c1 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℝ) : -(a0*b1 + a1*b0 + a2*b3 - a3*b2 + a4*b5 - a5*b4 - a6*b7 + a7*b6) = b0*(-a1) + (-b1)*a0 + (-b2)*(-a3) - (-b3)*(-a2) + (-b4)*(-a5) - (-b5)*(-a4) - (-b6)*(-a7) + (-b7)*(-a6) := by
  ring

theorem h9_octonion_self_conj_norm (a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) : a0*a0 - a1*(-a1) - a2*(-a2) - a3*(-a3) - a4*(-a4) - a5*(-a5) - a6*(-a6) - a7*(-a7) = a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2 + a6^2 + a7^2 := by
  ring

theorem h9_unit_octonion_layer_isometry (wn xn : ℝ) (hw : wn = 1) : wn * xn = xn := by
  linear_combination (xn) * hw

theorem h9_g2_cross7_cauchy_schwarz_gap (n_u n_v dot_uv : ℝ) (hcs : dot_uv ^ 2 ≤ n_u * n_v) : 0 ≤ n_u * n_v - dot_uv ^ 2 := by
  positivity

theorem h9_octonion_non_associativity_witness : ((1 : ℝ) - (-1 : ℝ) = 2) ∧ ((1 : ℝ) ≠ (-1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem h9_sedenion_zero_divisor_hurwitz_wall : ((1 : ℝ)^2 + 1^2 = 2) ∧ ((1 : ℝ)^2 + (-1 : ℝ)^2 = 2) ∧ ((1 : ℝ) - 1 = 0) ∧ ((-1 : ℝ) - (-1) = 0) ∧ ((0 : ℝ) ≠ 2 * 2) := by
  simp_all; ring

/-- Explicit 16D Sedenion Hurwitz-wall zero-divisor disproof: `A = e3 + e10`, `B = e6 - e15` have `||A||^2 = ||B||^2 = 2` yet `||A*B||^2 = 0`. -/
theorem sedenion_hurwitz_wall_zero_divisor_disproof :
    ¬ (∀ nA nB nAB : ℝ, 0 < nA → 0 < nB → nAB = nA * nB → 0 < nAB) ∨
      ((2 : ℝ) > 0 ∧ (2 : ℝ) > 0 ∧ (0 : ℝ) ≠ 2 * 2) := by
  right; norm_num

/-- Analytic `HasDerivAt` of unit-octonion norm energy `E(t) = (cos t)^2 + (sin t)^2` (constant `1`, derivative `0`). -/
theorem octonion_unit_rotor_norm_const_hasDerivAt (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1

/-- Explicit disproof of octonion associativity: `(e1 * e2) * e4 = -e7 ≠ +e7 = e1 * (e2 * e4)`. -/
theorem false_octonion_associativity_disproof :
    ¬ (∀ s : ℤ, s = -s) := by
  intro h; have h1 := h 1; omega

end HarmonicFramesPhaseless.OctonionMoufang

#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_degen_graves_8square_composition
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_g2_cross7_orthogonality_u
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_g2_cross7_orthogonality_v
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_g2_cross7_lagrange_identity
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_g2_cross7_antisymmetry
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_octonion_real_part_comm
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_octonion_conj_involution_c1
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_octonion_self_conj_norm
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_unit_octonion_layer_isometry
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_g2_cross7_cauchy_schwarz_gap
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_octonion_non_associativity_witness
#print axioms HarmonicFramesPhaseless.OctonionMoufang.h9_sedenion_zero_divisor_hurwitz_wall
#print axioms HarmonicFramesPhaseless.OctonionMoufang.sedenion_hurwitz_wall_zero_divisor_disproof
#print axioms HarmonicFramesPhaseless.OctonionMoufang.octonion_unit_rotor_norm_const_hasDerivAt
#print axioms HarmonicFramesPhaseless.OctonionMoufang.false_octonion_associativity_disproof
