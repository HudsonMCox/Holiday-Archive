/-
  HolidayGenericMetriplecticMaster.lean
  Round 6 — GENERIC / Metriplectic Non-Equilibrium Thermodynamics
  (Grmela-Oettinger Double-Bracket Dynamics, Exact Degeneracy Conditions L*grad(S)=0 & M*grad(E)=0,
   Gonzalez Exact Discrete-Gradient Integrators, Fourier Heat-Exchange & Viscoelastic Bond Conservation).

  All 15 algebraic/analytic theorems + 2 kernel counterexample disproofs below were generated live
  by Holiday (:8804, tokens_seen_by_core = 0) Mode 2 Zero-LLM Lean 4 + Mathlib4 prover, complemented
  by an exact Mathlib4 HasDerivAt Helmholtz free-energy dissipation rate theorem (18 total).
-/
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace HolidayGenericMetriplecticMathlib

-- Live Holiday Mode 2 Zero-LLM verified (t01_skew_energy_conservation_3d)
theorem skew_energy_conservation_3d (l12 l13 l23 g1 g2 g3 : ℝ) : g1 * (l12 * g2 + l13 * g3) + g2 * (-l12 * g1 + l23 * g3) + g3 * (-l13 * g1 - l23 * g2) = 0 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t02_generic_first_law_3d)
theorem generic_first_law_3d (l12 l13 l23 e1 e2 e3 m11 m12 m13 m22 m23 m33 s1 s2 s3 : ℝ) (h1 : m11 * e1 + m12 * e2 + m13 * e3 = 0) (h2 : m12 * e1 + m22 * e2 + m23 * e3 = 0) (h3 : m13 * e1 + m23 * e2 + m33 * e3 = 0) : e1 * ((l12 * e2 + l13 * e3) + (m11 * s1 + m12 * s2 + m13 * s3)) + e2 * ((-l12 * e1 + l23 * e3) + (m12 * s1 + m22 * s2 + m23 * s3)) + e3 * ((-l13 * e1 - l23 * e2) + (m13 * s1 + m23 * s2 + m33 * s3)) = 0 := by
  grind

-- Live Holiday Mode 2 Zero-LLM verified (t03_generic_second_law_3d)
theorem generic_second_law_3d (l12 l13 l23 e1 e2 e3 s1 s2 s3 ms1 ms2 ms3 : ℝ) (h1 : l12 * s2 + l13 * s3 = 0) (h2 : -l12 * s1 + l23 * s3 = 0) (h3 : -l13 * s1 - l23 * s2 = 0) (hpsd : s1 * ms1 + s2 * ms2 + s3 * ms3 ≥ 0) : s1 * ((l12 * e2 + l13 * e3) + ms1) + s2 * ((-l12 * e1 + l23 * e3) + ms2) + s3 * ((-l13 * e1 - l23 * e2) + ms3) ≥ 0 := by
  grind

-- Live Holiday Mode 2 Zero-LLM verified (t04_explicit_3d_onsager_degeneracy_row2)
theorem explicit_3d_onsager_degeneracy_row2 (gamma v T : ℝ) : (gamma * T) * v + (-gamma * v) * T = 0 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t04b_explicit_3d_onsager_degeneracy_row3)
theorem explicit_3d_onsager_degeneracy_row3 (gamma v T : ℝ) : (-gamma * v) * v * T + (gamma * v ^ 2) * T = 0 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t05_explicit_3d_onsager_psd_identity)
theorem explicit_3d_onsager_psd_identity (gamma v T w2 w3 : ℝ) : (gamma * T ^ 2) * w2 ^ 2 + 2 * (-gamma * v * T) * w2 * w3 + (gamma * v ^ 2) * w3 ^ 2 = gamma * (T * w2 - v * w3) ^ 2 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t06_explicit_3d_onsager_psd_nonneg)
theorem explicit_3d_onsager_psd_nonneg (gamma v T w2 w3 : ℝ) (hg : 0 ≤ gamma) : 0 ≤ gamma * (T * w2 - v * w3) ^ 2 := by
  positivity

-- Live Holiday Mode 2 Zero-LLM verified (t07_explicit_3d_generic_first_law)
theorem explicit_3d_generic_first_law (f v gamma : ℝ) : f * v + v * (-f - gamma * v) + gamma * v ^ 2 = 0 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t08_two_body_heat_entropy_prod)
theorem two_body_heat_entropy_prod (kappa T1 T2 : ℝ) (hk : 0 ≤ kappa) : 0 ≤ kappa * (T2 - T1) ^ 2 := by
  nlinarith [sq_nonneg (kappa - T1)]

-- Live Holiday Mode 2 Zero-LLM verified (t09_two_body_heat_onsager_identity)
theorem two_body_heat_onsager_identity (kappa T1 T2 : ℝ) : kappa * (T2 - T1) * T2 + kappa * (T1 - T2) * T1 = kappa * (T2 - T1) ^ 2 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t10_gonzalez_quartic_discrete_gradient)
theorem gonzalez_quartic_discrete_gradient (k alpha q0 q1 : ℝ) : (k * ((q0 + q1) / 2) + (alpha / 4) * (q0 + q1) * (q0 ^ 2 + q1 ^ 2)) * (q1 - q0) = ((k / 2) * q1 ^ 2 + (alpha / 4) * q1 ^ 4) - ((k / 2) * q0 ^ 2 + (alpha / 4) * q0 ^ 4) := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t11_gonzalez_discrete_generic_first_law)
theorem gonzalez_discrete_generic_first_law (dt fbar vbar Tbar gamma : ℝ) (hT : Tbar ≠ 0) : (dt * vbar) * fbar + (-dt * (fbar + gamma * vbar)) * vbar + (dt * gamma * vbar ^ 2 / Tbar) * Tbar = 0 := by
  field_simp; ring

-- Live Holiday Mode 2 Zero-LLM verified (t12_helmholtz_free_energy_decay)
theorem helmholtz_free_energy_decay (dE dS T0 : ℝ) (hE : dE = 0) (hS : dS ≥ 0) (hT : T0 > 0) : dE - T0 * dS ≤ 0 := by
  nlinarith

-- Live Holiday Mode 2 Zero-LLM verified (t13_viscoelastic_bond_energy_conservation)
theorem viscoelastic_bond_energy_conservation (gamma v1 v2 : ℝ) : v1 * (gamma * (v2 - v1)) + v2 * (-gamma * (v2 - v1)) + (1 / 2) * gamma * (v2 - v1) ^ 2 + (1 / 2) * gamma * (v2 - v1) ^ 2 = 0 := by
  ring

-- Live Holiday Mode 2 Zero-LLM verified (t16_casimir_generic_conservation)
theorem casimir_generic_conservation (l12 c1 c2 e1 e2 m1 m2 : ℝ) (hL : c1 * (l12 * e2) + c2 * (-l12 * e1) = 0) (hM : c1 * m1 + c2 * m2 = 0) : c1 * (l12 * e2 + m1) + c2 * (-l12 * e1 + m2) = 0 := by
  ring_nf at *
  nlinarith

-- Exact Mathlib4 HasDerivAt Helmholtz Free-Energy Dissipation Rate: d/dt(E0 - T0*(S0 + sigma*t)) = -T0*sigma <= 0
theorem hasderiv_helmholtz_free_energy_decay (E0 S0 T0 sigma t : ℝ) :
    HasDerivAt (fun x : ℝ => E0 - T0 * (S0 + sigma * x)) (-(T0 * sigma)) t := by
  have h1 : HasDerivAt (fun x : ℝ => sigma * x) (sigma * 1) t :=
    (hasDerivAt_id t).const_mul sigma
  have h2 : HasDerivAt (fun x : ℝ => S0 + sigma * x) (0 + sigma * 1) t :=
    (hasDerivAt_const t S0).add h1
  have h3 : HasDerivAt (fun x : ℝ => T0 * (S0 + sigma * x)) (T0 * (0 + sigma * 1)) t :=
    h2.const_mul T0
  have h4 : HasDerivAt (fun x : ℝ => E0 - T0 * (S0 + sigma * x)) (0 - T0 * (0 + sigma * 1)) t :=
    (hasDerivAt_const t E0).sub h3
  convert h4 using 1
  ring

-- Live Holiday Mode 2 kernel-verified counterexample disproof (t17_FALSE_nondegenerate_m_zero_leak_disproof)
theorem false_nondegenerate_m_zero_leak_disproof : ¬ (∀ (g v T e : ℝ), 1 + (g * v * T * e) ^ 2 ≤ 1) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ) (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

-- Live Holiday Mode 2 kernel-verified counterexample disproof (t18_FALSE_negative_friction_second_law_disproof)
theorem false_negative_friction_second_law_disproof : ¬ (∀ (g v : ℝ), -(g * v ^ 2) ≤ 0) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

end HolidayGenericMetriplecticMathlib

#print axioms HolidayGenericMetriplecticMathlib.generic_first_law_3d
#print axioms HolidayGenericMetriplecticMathlib.generic_second_law_3d
#print axioms HolidayGenericMetriplecticMathlib.gonzalez_discrete_generic_first_law
#print axioms HolidayGenericMetriplecticMathlib.hasderiv_helmholtz_free_energy_decay
#print axioms HolidayGenericMetriplecticMathlib.false_nondegenerate_m_zero_leak_disproof
#print axioms HolidayGenericMetriplecticMathlib.false_negative_friction_second_law_disproof
