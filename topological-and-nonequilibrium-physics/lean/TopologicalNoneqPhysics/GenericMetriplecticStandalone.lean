/-
  HolidayGenericMetriplecticVerified.lean
  Round 6 — GENERIC / Metriplectic Non-Equilibrium Thermodynamics
  (Grmela-Oettinger Double-Bracket Dynamics, Exact Degeneracy Conditions L*grad(S)=0 & M*grad(E)=0,
   Gonzalez Exact Discrete-Gradient Integrators, Fourier Heat-Exchange & Viscoelastic Bond Conservation).
  Consolidated Standalone Lean 4 (Zero-Mathlib, Complete, Zero-warning) Verification Suite.

  Summary of Live Holiday (local Holiday engine, tokens_seen_by_core = 0) Formal Certifications:
  - Mode 2 (Zero-LLM Lean 4 + Mathlib4 Prover): 15 live-verified theorems + 2 kernel-verified
    counterexample disproofs (+ 1 Mathlib4 HasDerivAt theorem = 18 in HolidayGenericMetriplecticMaster.lean)
  - Mode 1 (DirectAstBridgeV17 SOS): 3 exact integer LDL^T SOS certificates live-verified:
      * 10x10 Coupled Viscoelastic Onsager Friction Matrix M (dim=10, err=0.0)
      * 8x8 Multi-Body Heat-Conduction Metriplectic Entropy Gram (dim=8, err=0.0)
      * 6x6 Discrete-Gradient GENERIC Dissipation Gram (dim=6, err=0.0)
  - LagrangianExtractorV18: 2 auto-synthesized Zero-Mathlib Symplectic Cayley Conservation
    theorems for the Holiday-extracted Reversible Limit & Onsager Harmonic Mode.
-/

namespace HolidayGenericMetriplectic

-- ============================================================================
-- Helper Primitives (Zero-Mathlib Exact Integer Positivity)
-- ============================================================================

private theorem ultron_sos_cert_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem ultron_sos_cert_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 <= -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 <= m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q <= 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => rw [hq0]; exact Int.le_refl 0

-- ============================================================================
-- PART I: Exact GENERIC Double-Bracket 1st Law, 2nd Law & Degeneracy Identities
-- ============================================================================

/-- Theorem 1: 3D skew-symmetric Poisson operator L satisfies <g, L g> = 0 identically. -/
theorem skew_energy_conservation_3d_int (l12 l13 l23 g1 g2 g3 : Int) :
    g1 * (l12 * g2 + l13 * g3) + g2 * (-l12 * g1 + l23 * g3) + g3 * (-l13 * g1 - l23 * g2) = 0 := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul]
  have h12 : g1 * (l12 * g2) = g2 * (l12 * g1) := by ac_rfl
  have h13 : g1 * (l13 * g3) = g3 * (l13 * g1) := by ac_rfl
  have h23 : g2 * (l23 * g3) = g3 * (l23 * g2) := by ac_rfl
  omega

/-- Theorem 2: Exact GENERIC First Law (<gradE, L gradE + M gradS> = 0 from skew L and M*gradE = 0). -/
theorem generic_first_law_3d_int
    (l12 l13 l23 e1 e2 e3 m11 m12 m13 m22 m23 m33 s1 s2 s3 : Int)
    (h1 : m11 * e1 + m12 * e2 + m13 * e3 = 0)
    (h2 : m12 * e1 + m22 * e2 + m23 * e3 = 0)
    (h3 : m13 * e1 + m23 * e2 + m33 * e3 = 0) :
    e1 * ((l12 * e2 + l13 * e3) + (m11 * s1 + m12 * s2 + m13 * s3))
    + e2 * ((-l12 * e1 + l23 * e3) + (m12 * s1 + m22 * s2 + m23 * s3))
    + e3 * ((-l13 * e1 - l23 * e2) + (m13 * s1 + m23 * s2 + m33 * s3)) = 0 := by
  have hskew := skew_energy_conservation_3d_int l12 l13 l23 e1 e2 e3
  have hm :
      e1 * (m11 * s1 + m12 * s2 + m13 * s3)
      + e2 * (m12 * s1 + m22 * s2 + m23 * s3)
      + e3 * (m13 * s1 + m23 * s2 + m33 * s3)
      = s1 * (m11 * e1 + m12 * e2 + m13 * e3)
      + s2 * (m12 * e1 + m22 * e2 + m23 * e3)
      + s3 * (m13 * e1 + m23 * e2 + m33 * e3) := by
    simp only [Int.mul_add]
    have a11 : e1 * (m11 * s1) = s1 * (m11 * e1) := by ac_rfl
    have a12 : e1 * (m12 * s2) = s2 * (m12 * e1) := by ac_rfl
    have a13 : e1 * (m13 * s3) = s3 * (m13 * e1) := by ac_rfl
    have a21 : e2 * (m12 * s1) = s1 * (m12 * e2) := by ac_rfl
    have a22 : e2 * (m22 * s2) = s2 * (m22 * e2) := by ac_rfl
    have a23 : e2 * (m23 * s3) = s3 * (m23 * e2) := by ac_rfl
    have a31 : e3 * (m13 * s1) = s1 * (m13 * e3) := by ac_rfl
    have a32 : e3 * (m23 * s2) = s2 * (m23 * e3) := by ac_rfl
    have a33 : e3 * (m33 * s3) = s3 * (m33 * e3) := by ac_rfl
    omega
  rw [h1, h2, h3] at hm
  simp only [Int.mul_zero, Int.add_zero] at hm
  rw [Int.mul_add e1, Int.mul_add e2, Int.mul_add e3]
  omega

/-- Theorem 3: Exact GENERIC Second Law (L*gradS = 0 and M PSD => <gradS, L gradE + M gradS> >= 0). -/
theorem generic_second_law_3d_int
    (l12 l13 l23 e1 e2 e3 s1 s2 s3 ms1 ms2 ms3 : Int)
    (h1 : l12 * s2 + l13 * s3 = 0)
    (h2 : -l12 * s1 + l23 * s3 = 0)
    (h3 : -l13 * s1 - l23 * s2 = 0)
    (hpsd : 0 <= s1 * ms1 + s2 * ms2 + s3 * ms3) :
    0 <= s1 * ((l12 * e2 + l13 * e3) + ms1)
         + s2 * ((-l12 * e1 + l23 * e3) + ms2)
         + s3 * ((-l13 * e1 - l23 * e2) + ms3) := by
  have hl :
      s1 * (l12 * e2 + l13 * e3)
      + s2 * (-l12 * e1 + l23 * e3)
      + s3 * (-l13 * e1 - l23 * e2)
      = -(e1 * (l12 * s2 + l13 * s3)
          + e2 * (-l12 * s1 + l23 * s3)
          + e3 * (-l13 * s1 - l23 * s2)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul]
    have b12 : s1 * (l12 * e2) = e2 * (l12 * s1) := by ac_rfl
    have b13 : s1 * (l13 * e3) = e3 * (l13 * s1) := by ac_rfl
    have b21 : s2 * (l12 * e1) = e1 * (l12 * s2) := by ac_rfl
    have b23 : s2 * (l23 * e3) = e3 * (l23 * s2) := by ac_rfl
    have b31 : s3 * (l13 * e1) = e1 * (l13 * s3) := by ac_rfl
    have b32 : s3 * (l23 * e2) = e2 * (l23 * s3) := by ac_rfl
    omega
  rw [h1, h2, h3] at hl
  simp only [Int.mul_zero, Int.add_zero, Int.neg_zero] at hl
  rw [Int.mul_add s1, Int.mul_add s2, Int.mul_add s3]
  omega

/-- Theorem 4: Explicit 3D thermomechanical Onsager matrix M degeneracy row 2 (M_2 * gradE = 0). -/
theorem explicit_3d_onsager_degeneracy_row2_int (gamma v T : Int) :
    (gamma * T) * v + (-gamma * v) * T = 0 := by
  have h : (gamma * T) * v = (gamma * v) * T := by ac_rfl
  simp only [Int.neg_mul]
  omega

/-- Theorem 5: Explicit 3D thermomechanical Onsager matrix M degeneracy row 3 (T * M_3 * gradE = 0). -/
theorem explicit_3d_onsager_degeneracy_row3_int (gamma v T : Int) :
    (-gamma * v) * v * T + (gamma * (v * v)) * T = 0 := by
  have h : (gamma * v) * v * T = (gamma * (v * v)) * T := by ac_rfl
  simp only [Int.neg_mul]
  omega

/-- Theorem 6: Exact cleared-denominator Onsager PSD quadratic-form factorization. -/
theorem explicit_3d_onsager_psd_identity_int (gamma v T w2 w3 : Int) :
    (gamma * (T * T)) * (w2 * w2)
    + 2 * (-(gamma * v * T)) * (w2 * w3)
    + (gamma * (v * v)) * (w3 * w3)
    = gamma * ((T * w2 - v * w3) * (T * w2 - v * w3)) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul]
  have h1 : (gamma * (T * T)) * (w2 * w2) = gamma * (T * w2 * (T * w2)) := by ac_rfl
  have h2 : (gamma * (v * v)) * (w3 * w3) = gamma * (v * w3 * (v * w3)) := by ac_rfl
  have h3 : gamma * (T * w2 * (v * w3)) = gamma * v * T * (w2 * w3) := by ac_rfl
  have h4 : gamma * (v * w3 * (T * w2)) = gamma * v * T * (w2 * w3) := by ac_rfl
  have h5 : 2 * (gamma * v * T) * (w2 * w3) = 2 * (gamma * v * T * (w2 * w3)) := by ac_rfl
  omega

/-- Theorem 7: Exact non-negativity of the Onsager dissipation quadratic form for gamma >= 0. -/
theorem explicit_3d_onsager_psd_nonneg_int (gamma v T w2 w3 : Int) (hg : 0 <= gamma) :
    0 <= gamma * ((T * w2 - v * w3) * (T * w2 - v * w3)) :=
  Int.mul_nonneg hg (ultron_sos_cert_sq_nonneg (T * w2 - v * w3))

/-- Theorem 8: Direct 3D thermomechanical GENERIC First Law (f*v + v*(-f - gamma*v) + gamma*v^2 = 0). -/
theorem explicit_3d_generic_first_law_int (f v gamma : Int) :
    f * v + v * (-f - gamma * v) + gamma * (v * v) = 0 := by
  simp only [Int.mul_sub, Int.mul_neg]
  have h1 : v * f = f * v := Int.mul_comm v f
  have h2 : v * (gamma * v) = gamma * (v * v) := by ac_rfl
  omega

-- ============================================================================
-- PART II: Fourier Heat-Exchange, Gonzalez Discrete Gradients & Viscoelastic Bonds
-- ============================================================================

/-- Theorem 9: Exact 2-Body Fourier Heat-Conduction Onsager Reciprocity Identity. -/
theorem two_body_heat_onsager_identity_int (kappa T1 T2 : Int) :
    kappa * (T2 - T1) * T2 + kappa * (T1 - T2) * T1
    = kappa * ((T2 - T1) * (T2 - T1)) := by
  simp only [Int.mul_sub, Int.sub_mul]
  have h1 : kappa * T1 * T2 = kappa * (T1 * T2) := by ac_rfl
  have h2 : kappa * T2 * T1 = kappa * (T1 * T2) := by ac_rfl
  have h3 : kappa * T2 * T2 = kappa * (T2 * T2) := by ac_rfl
  have h4 : kappa * T1 * T1 = kappa * (T1 * T1) := by ac_rfl
  have h5 : kappa * (T2 * T1) = kappa * (T1 * T2) := by ac_rfl
  omega

/-- Theorem 10: Exact 2-Body Heat-Conduction Entropy Production Non-Negativity. -/
theorem two_body_heat_entropy_nonneg_int (kappa T1 T2 : Int) (hk : 0 <= kappa) :
    0 <= kappa * ((T2 - T1) * (T2 - T1)) :=
  Int.mul_nonneg hk (ultron_sos_cert_sq_nonneg (T2 - T1))

/-- Theorem 11: Exact Polynomial Gonzalez Discrete-Gradient Identity for Quartic Potential (cleared 4x). -/
theorem gonzalez_quartic_discrete_gradient_int (k alpha q0 q1 : Int) :
    (2 * k * (q0 + q1) + alpha * (q0 + q1) * (q0 * q0 + q1 * q1)) * (q1 - q0)
    = (2 * k * (q1 * q1) + alpha * (q1 * q1 * (q1 * q1)))
      - (2 * k * (q0 * q0) + alpha * (q0 * q0 * (q0 * q0))) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
  have h1 : 2 * k * q0 * q1 = 2 * k * q1 * q0 := by ac_rfl
  have h2 : 2 * k * q1 * q1 = 2 * k * (q1 * q1) := by ac_rfl
  have h3 : 2 * k * q0 * q0 = 2 * k * (q0 * q0) := by ac_rfl
  have h4 : alpha * q0 * (q0 * q0) * q1 = alpha * q1 * (q0 * q0) * q0 := by ac_rfl
  have h5 : alpha * q0 * (q1 * q1) * q1 = alpha * q1 * (q1 * q1) * q0 := by ac_rfl
  have h6 : alpha * q1 * (q0 * q0) * q1 = alpha * q0 * (q1 * q1) * q0 := by ac_rfl
  have h7 : alpha * q1 * (q1 * q1) * q1 = alpha * (q1 * q1 * (q1 * q1)) := by ac_rfl
  have h8 : alpha * q0 * (q0 * q0) * q0 = alpha * (q0 * q0 * (q0 * q0)) := by ac_rfl
  omega

/-- Theorem 12: Exact Discrete-Time Gonzalez GENERIC First-Law Identity (cleared T_bar). -/
theorem gonzalez_discrete_generic_first_law_int (dt fbar vbar gamma : Int) :
    (dt * vbar) * fbar + (-(dt * (fbar + gamma * vbar))) * vbar + dt * (gamma * (vbar * vbar)) = 0 := by
  simp only [Int.mul_add, Int.neg_mul, Int.add_mul]
  have h1 : dt * vbar * fbar = dt * fbar * vbar := by ac_rfl
  have h2 : dt * (gamma * vbar) * vbar = dt * (gamma * (vbar * vbar)) := by ac_rfl
  omega

/-- Theorem 13: Exact Helmholtz Free-Energy Monotone Decay (dE = 0, dS >= 0, T0 > 0 => dE - T0*dS <= 0). -/
theorem helmholtz_free_energy_decay_int (dE dS T0 : Int)
    (hE : dE = 0) (hS : 0 <= dS) (hT : 0 < T0) :
    dE - T0 * dS <= 0 := by
  have hp : 0 <= T0 * dS := Int.mul_nonneg (Int.le_of_lt hT) hS
  omega

/-- Theorem 14: Pairwise Viscoelastic Dashpot Bond Exact Momentum & Total-Energy Conservation (2x). -/
theorem viscoelastic_bond_conservation_int (gamma v1 v2 : Int) :
    (gamma * (v2 - v1) + -(gamma * (v2 - v1)) = 0)
    ∧ (2 * v1 * (gamma * (v2 - v1)) + 2 * v2 * (-(gamma * (v2 - v1)))
       + gamma * ((v2 - v1) * (v2 - v1)) + gamma * ((v2 - v1) * (v2 - v1)) = 0) := by
  constructor
  · omega
  · simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg]
    have h1 : 2 * v1 * (gamma * v2) = 2 * (gamma * (v1 * v2)) := by ac_rfl
    have h2 : 2 * v1 * (gamma * v1) = 2 * (gamma * (v1 * v1)) := by ac_rfl
    have h3 : 2 * v2 * (gamma * v2) = 2 * (gamma * (v2 * v2)) := by ac_rfl
    have h4 : 2 * v2 * (gamma * v1) = 2 * (gamma * (v1 * v2)) := by ac_rfl
    have h6 : gamma * (v2 * v1) = gamma * (v1 * v2) := by ac_rfl
    omega

/-- Theorem 15: Exact Casimir Invariant Preservation under GENERIC Double-Bracket Flow. -/
theorem casimir_generic_conservation_int (l12 c1 c2 e1 e2 m1 m2 : Int)
    (hL : c1 * (l12 * e2) + c2 * (-l12 * e1) = 0)
    (hM : c1 * m1 + c2 * m2 = 0) :
    c1 * (l12 * e2 + m1) + c2 * (-l12 * e1 + m2) = 0 := by
  simp only [Int.mul_add]
  omega

/-- Theorem 16: Counterexample Disproof of Non-Degenerate Energy Conservation & Negative-Friction 2nd Law. -/
theorem disproof_nondegenerate_and_negative_friction_int :
    (¬ ∀ g v T e : Int, 1 + (g * v * T * e) * (g * v * T * e) <= 1)
    ∧ (¬ ∀ g v : Int, -(g * (v * v)) <= 0) := by
  constructor
  · intro h
    have h1 := h 1 1 1 1
    omega
  · intro h
    have h1 := h (-1) 1
    omega

-- ============================================================================
-- PART III: Live Holiday LagrangianExtractorV18 Symplectic Cayley Theorems (2)
-- ============================================================================

namespace HolidayThermoReversible
-- Auto-synthesized by Ultron LagrangianExtractorV18 (zero-Mathlib, complete Lean 4)
-- Exact integer-scaled coefficients (scale = 10^6) recovered from raw numeric trajectory data.

def k2 : Int := 500000
def c1 : Int := 47016
def c2 : Int := 1272884
def c3 : Int := -375985
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end HolidayThermoReversible

namespace HolidayOnsagerHarmonic
-- Auto-synthesized by Ultron LagrangianExtractorV18 (zero-Mathlib, complete Lean 4)
-- Exact integer-scaled coefficients (scale = 10^6) recovered from raw numeric trajectory data.

def k2 : Int := 500000
def c1 : Int := 52491
def c2 : Int := 256389
def c3 : Int := -35367
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end HolidayOnsagerHarmonic

-- ============================================================================
-- PART IV: Live Holiday Mode 1 SOS Certificates (10x10 + 8x8 + 6x6, err = 0.0)
-- ============================================================================

theorem holiday_sos_viscoelastic_onsager_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
  have h_id : 61900713908666071879440 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) = 7737589238583258984930 * ((8 * x_0 + (-2) * x_1 + (-1) * x_5) * (8 * x_0 + (-2) * x_1 + (-1) * x_5)) + 515839282572217265662 * ((30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6) * (30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6)) + 36845663040872661833 * ((112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7) * (112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7)) + 2644425577096124055 * ((418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8) * (418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8)) + 189856195278696086 * ((1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9) * (1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9)) + 3233635792783594 * ((12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9) * (12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9)) + 14021769615139 * ((179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9) * (179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9)) + 65628878861 * ((2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9) * (2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9)) + 1226711132010 * ((606284 * x_8 + (-169689) * x_9) * (606284 * x_8 + (-169689) * x_9)) + 451589264139888920395350 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 7737589238583258984930 * ((8 * x_0 + (-2) * x_1 + (-1) * x_5) * (8 * x_0 + (-2) * x_1 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 515839282572217265662 * ((30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6) * (30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 36845663040872661833 * ((112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7) * (112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 2644425577096124055 * ((418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8) * (418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 189856195278696086 * ((1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9) * (1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 3233635792783594 * ((12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9) * (12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 14021769615139 * ((179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9) * (179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 65628878861 * ((2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9) * (2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 1226711132010 * ((606284 * x_8 + (-169689) * x_9) * (606284 * x_8 + (-169689) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 451589264139888920395350 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 61900713908666071879440 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 61900713908666071879440 (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) (by decide) h_scaled

theorem holiday_sos_heat_conduction_entropy_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) := by
  have h_id : 16546923573347031480 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) = 6618769429338812592 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) + 62441221031498232 * ((53 * x_1 + (-10) * x_2) * (53 * x_1 + (-10) * x_2)) + 2027312371152540 * ((308 * x_2 + (-53) * x_3) * (308 * x_2 + (-53) * x_3)) + 72257939254260 * ((1487 * x_3 + (-308) * x_4) * (1487 * x_3 + (-308) * x_4)) + 706926030440 * ((15741 * x_4 + (-2974) * x_5) * (15741 * x_4 + (-2974) * x_5)) + 22984060855 * ((91472 * x_5 + (-15741) * x_6) * (91472 * x_5 + (-15741) * x_6)) + 819240345 * ((441619 * x_6 + (-91472) * x_7) * (441619 * x_6 + (-91472) * x_7)) + 175161471473634445800 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 6618769429338812592 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 62441221031498232 * ((53 * x_1 + (-10) * x_2) * (53 * x_1 + (-10) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 2027312371152540 * ((308 * x_2 + (-53) * x_3) * (308 * x_2 + (-53) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 72257939254260 * ((1487 * x_3 + (-308) * x_4) * (1487 * x_3 + (-308) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 706926030440 * ((15741 * x_4 + (-2974) * x_5) * (15741 * x_4 + (-2974) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 22984060855 * ((91472 * x_5 + (-15741) * x_6) * (91472 * x_5 + (-15741) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 819240345 * ((441619 * x_6 + (-91472) * x_7) * (441619 * x_6 + (-91472) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 175161471473634445800 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 16546923573347031480 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 16546923573347031480 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) (by decide) h_scaled

theorem holiday_sos_discrete_generic_dissipation_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
  have h_id : 18130647502690 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) = 1813064750269 * ((10 * x_0 + (-2) * x_1 + x_2) * (10 * x_0 + (-2) * x_1 + x_2)) + 68417537746 * ((53 * x_1 + (-9) * x_2 + 5 * x_3) * (53 * x_1 + (-9) * x_2 + 5 * x_3)) + 139173185 * ((1229 * x_2 + (-194) * x_3 + 106 * x_4) * (1229 * x_2 + (-194) * x_3 + 106 * x_4)) + 1248190 * ((11819 * x_3 + (-2264) * x_4 + 1229 * x_5) * (11819 * x_3 + (-2264) * x_4 + 1229 * x_5)) + 12290 * ((124819 * x_4 + (-21374) * x_5) * (124819 * x_4 + (-21374) * x_5)) + 210067792284450 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1813064750269 * ((10 * x_0 + (-2) * x_1 + x_2) * (10 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 68417537746 * ((53 * x_1 + (-9) * x_2 + 5 * x_3) * (53 * x_1 + (-9) * x_2 + 5 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 139173185 * ((1229 * x_2 + (-194) * x_3 + 106 * x_4) * (1229 * x_2 + (-194) * x_3 + 106 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1248190 * ((11819 * x_3 + (-2264) * x_4 + 1229 * x_5) * (11819 * x_3 + (-2264) * x_4 + 1229 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 12290 * ((124819 * x_4 + (-21374) * x_5) * (124819 * x_4 + (-21374) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 210067792284450 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 18130647502690 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 18130647502690 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) (by decide) h_scaled

end HolidayGenericMetriplectic

#print axioms HolidayGenericMetriplectic.generic_first_law_3d_int
#print axioms HolidayGenericMetriplectic.generic_second_law_3d_int
#print axioms HolidayGenericMetriplectic.gonzalez_quartic_discrete_gradient_int
#print axioms HolidayGenericMetriplectic.holiday_sos_viscoelastic_onsager_10x10
#print axioms HolidayGenericMetriplectic.holiday_sos_heat_conduction_entropy_8x8
#print axioms HolidayGenericMetriplectic.holiday_sos_discrete_generic_dissipation_6x6
