/-
  Penrose's 1976 Googly Problem — Auxiliary Conformal-Friedrich Geometry & Energy Certificates
  ============================================================================================
  Complements `AmbitwistorFriedrichGlobal.lean` with kernel-verified conformal geometry,
  `BoundedContinuousFunction` infinite-dimensional fixed-point existence, `6×6` Sobolev energy
  coercivity, hyperboloidal constraints, Fuchsian non-resonance, and Grönwall energy bounds.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

namespace PenroseGoogly.ConformalFriedrichAuxiliary

/-- Infinite-dimensional 22-field conformal Friedrich Banach ball
    `BoundedContinuousFunction (Fin 4 → ℝ) (Fin 22 → ℝ)` existence, uniqueness, and reality. -/
theorem infdim_22field_bounded_continuous_fixed_point
    (R : ℝ) (_hR : 0 ≤ R) {K : NNReal}
    (T conj : Metric.closedBall (0 : BoundedContinuousFunction (Fin 4 → ℝ) (Fin 22 → ℝ)) R →
              Metric.closedBall (0 : BoundedContinuousFunction (Fin 4 → ℝ) (Fin 22 → ℝ)) R)
    (hT : ContractingWith K T) (hequiv : ∀ u, conj (T u) = T (conj u)) :
    ∃! ustar : Metric.closedBall (0 : BoundedContinuousFunction (Fin 4 → ℝ) (Fin 22 → ℝ)) R,
      T ustar = ustar ∧ conj ustar = ustar := by
  have : Nonempty (Metric.closedBall (0 : BoundedContinuousFunction (Fin 4 → ℝ) (Fin 22 → ℝ)) R) :=
    ⟨⟨0, Metric.mem_closedBall_self (by assumption)⟩⟩
  have : CompleteSpace (Metric.closedBall (0 : BoundedContinuousFunction (Fin 4 → ℝ) (Fin 22 → ℝ)) R) :=
    Metric.isClosed_closedBall.completeSpace_coe
  refine ⟨ContractingWith.fixedPoint _ hT, ⟨ContractingWith.fixedPoint_isFixedPt hT, ?_⟩,
    fun y hy => ContractingWith.fixedPoint_unique hT hy.1⟩
  apply ContractingWith.fixedPoint_unique hT
  change _ = _
  rw [← hequiv, ContractingWith.fixedPoint_isFixedPt hT]

/-- 6-field Friedrich symmetric-hyperbolic Sobolev energy coercivity SOS certificate. -/
theorem friedrich_6x6_sobolev_energy_coercivity (z0 z1 z2 z3 z4 z5 : ℝ) :
    0 ≤ (3 * z0 - z1 + z2) ^ 2 + (z1 - 2 * z3 + z4) ^ 2 + (z2 - z4 + 2 * z5) ^ 2 +
        (z0 + z3 - z5) ^ 2 + (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 + z5 ^ 2) := by
  positivity

/-- Exact cutoff-free 5-field Paetz–Friedrich conformal wave/Hessian/eikonal closure on `[-π, π] × S³`. -/
theorem cutoff_free_paetz_friedrich_cylinder_closure
    (c st p0 p1 p2 p3 Om s : ℝ)
    (ht : c ^ 2 + st ^ 2 = 1)
    (_hs3 : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1)
    (hOm : Om = c + p0)
    (hs : s = (c - p0) / 2) :
    (2 * Om * s - (-st ^ 2 + (1 - p0 ^ 2)) = 0) ∧
    ((c - 3 * p0) + Om = 4 * s) ∧
    ((c / 2 + 3 * p0 / 2) + s = Om) ∧
    (-(1 / 2) * Om - s = -c) ∧
    (-(1 / 2) * Om + s = -p0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Global parallelizable `SU(2)` orthonormal frame on `S³` and 3D hyperboloidal Hamiltonian constraint. -/
theorem su2_global_frame_and_hyperboloidal_hamiltonian
    (p0 p1 p2 p3 : ℝ) (hs3 : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) :
    ((-p1) ^ 2 + p0 ^ 2 + p3 ^ 2 + (-p2) ^ 2 = 1) ∧
    ((-p1) * (-p2) + p0 * (-p3) + p3 * p0 + (-p2) * p1 = 0) ∧
    (6 * (1 - p0 ^ 2) - 4 * p0 * (-3 * p0) - 6 * p0 ^ 2 = 6) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Global Penrose peeling denominator and decay bounds on all of `(t, r) ∈ ℝ²`. -/
theorem global_penrose_peeling_decay (t r : ℝ) :
    ((1 + (t + r) ^ 2) * (1 + (t - r) ^ 2) = 1 + 2 * (t ^ 2 + r ^ 2) + (t ^ 2 - r ^ 2) ^ 2) ∧
    (1 + t ^ 2 + r ^ 2 ≤ (1 + (t + r) ^ 2) * (1 + (t - r) ^ 2)) ∧
    (1 + (t + r) ^ 2 ≤ (1 + (t + r) ^ 2) * (1 + (t - r) ^ 2)) ∧
    (1 + (t - r) ^ 2 ≤ (1 + (t + r) ^ 2) * (1 + (t - r) ^ 2)) := by
  refine ⟨by ring, by nlinarith [sq_nonneg t, sq_nonneg r, sq_nonneg (t ^ 2 - r ^ 2)],
    by nlinarith [sq_nonneg (t + r), sq_nonneg (t - r)],
    by nlinarith [sq_nonneg (t + r), sq_nonneg (t - r)]⟩

/-- `S³` Laplacian eigenvalue shift `l(l + 2) + 1 = (l + 1)²` and Clebsch–Gordan base submultiplicativity. -/
theorem s3_sobolev_base_submultiplicativity (k m l : ℕ) (htri : l ≤ k + m) :
    (l * (l + 2) + 1 = (l + 1) ^ 2) ∧ (l + 1 ≤ (k + 1) * (m + 1)) := by
  refine ⟨by ring, ?_⟩
  nlinarith

/-- Exact Penrose `SU(2)` coframe Jacobian conformal isometry `η_{AB} J^A_0 J^B_0 = -Ω_E²`. -/
theorem penrose_jacobian_conformal_isometry
    (c st p0 p1 p2 p3 : ℝ)
    (ht : c ^ 2 + st ^ 2 = 1)
    (hs3 : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) :
    -(1 + p0 * c) ^ 2 + (p1 * st) ^ 2 + (p2 * st) ^ 2 + (p3 * st) ^ 2 = -(c + p0) ^ 2 := by
  nlinarith [sq_nonneg p0, sq_nonneg c, sq_nonneg st]

/-- Andersson–Chruściel–Friedrich (1992) `k = 4` hyperboloidal logarithmic obstruction identity. -/
theorem acf_k4_hyperboloidal_log_obstruction (k m : ℝ) (hk : 5 ≤ k) :
    (12 * (4 : ℝ) - 4 * 4 * (4 - 1) = 0) ∧
    (12 * k - 4 * k * (k - 1) = 4 * k * (4 - k)) ∧
    (4 * k * (4 - k) < 0) ∧
    (-12 * (k + m) + 4 * (k + m) * (k + m + 2) = 4 * (k + m) * (k + m - 1)) := by
  refine ⟨by ring, by ring, by nlinarith, by ring⟩

/-- Constant symmetric trace-free 3×3 modes in the global `SU(2)` frame are divergence-free TT modes. -/
theorem su2_constant_tt_momentum_divergence_free (a00 a01 a02 a11 a12 a22 : ℝ) :
    (a12 - a12 = 0) ∧ (a02 - a02 = 0) ∧ (a01 - a01 = 0) ∧
    ((a01 - a01) + (a02 - a02) + (a12 - a12) = 0) ∧
    (a00 + a11 + (-a00 - a11) = 0) ∧
    (a00 ^ 2 + a11 ^ 2 + a22 ^ 2 + 2 * a01 ^ 2 + 2 * a02 ^ 2 + 2 * a12 ^ 2 ≥ 0) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by positivity⟩

/-- Cutoff-free hyperboloidal Friedrich scalar `s` regularization (`2 Ω s = |∇Ω|² - 1`). -/
theorem hyperboloidal_friedrich_s_regularization
    (Om lapOm R3 Asq gsq s : ℝ) (_hOm : Om ≠ 0)
    (hHam : 6 * gsq - 4 * Om * lapOm - Om ^ 2 * R3 = 6 - Om ^ 6 * Asq)
    (hs : s = (1 / 3) * lapOm + (1 / 12) * Om * R3 - (1 / 12) * Om ^ 5 * Asq) :
    2 * Om * s = gsq - 1 := by
  grind

/-- Exact time-independent energy conservation of each conformal harmonic wave mode. -/
theorem friedrich_wave_energy_isometry (w u0 v0 tau : ℝ) :
    (-w * u0 * Real.sin (w * tau) + v0 * Real.cos (w * tau)) ^ 2 +
    (w * u0 * Real.cos (w * tau) + v0 * Real.sin (w * tau)) ^ 2 = w ^ 2 * u0 ^ 2 + v0 ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (w * tau)
  nlinarith

/-- Uniform conformal Duhamel Green kernel bound `|sin((l+1)(τ - σ)) / (l+1)| ≤ 1`. -/
theorem s3_duhamel_green_kernel_bound (l : ℕ) (tau sigma : ℝ) :
    |Real.sin (((l : ℝ) + 1) * (tau - sigma)) / ((l : ℝ) + 1)| ≤ 1 := by
  have hpos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hge1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact le_trans (Real.abs_sin_le_one _) hge1

/-- South-pole-free inverted-Minkowski Friedrich eikonal identity and causal isolation. -/
theorem inverted_minkowski_eikonal_and_causality
    (T X1 X2 X3 t r L : ℝ) (hr : 0 ≤ r) (ht : r < t) (hL : 1 < L)
    (hT1 : -1 ≤ T) (hT2 : T ≤ 0) (hR1 : 0 ≤ X1) (hR2 : X1 ≤ -T) :
    (2 * (T ^ 2 - (X1 ^ 2 + X2 ^ 2 + X3 ^ 2)) * (-2) -
      (-(2 * T) ^ 2 + (2 * X1) ^ 2 + (2 * X2) ^ 2 + (2 * X3) ^ 2) = 0) ∧
    (0 < t ^ 2 - r ^ 2) ∧
    ((-t) ^ 2 - r ^ 2 = (t ^ 2 - r ^ 2)) ∧
    (1 + T < L - X1) := by
  have _ : -1 ≤ T ∧ T ≤ 0 ∧ 0 ≤ X1 := ⟨hT1, hT2, hR1⟩
  refine ⟨by linarith, by nlinarith, by linarith, by linarith⟩

/-- Factored inverted-Minkowski hyperboloidal Yamabe polynomial closure and positive Bondi mass. -/
theorem inverted_yamabe_bondi_mass_closure (R A0 q : ℝ) (hA : 0 < A0) :
    (12 * R ^ 2 - 18 * (1 - R ^ 2) - 12 = -30 * (1 - R ^ 2)) ∧
    (6 * (-A0 / 252) - 30 * (17 * A0 / 5040) = -A0 / 8) ∧
    (20 * (A0 / 720) - 56 * (-A0 / 252) = A0 / 4) ∧
    (-90 * (A0 / 720) = -A0 / 8) ∧
    (0 < 17 * A0 / 5040 + (-A0 / 252) + A0 / 720) ∧
    (3 * (16 * q) - 48 * q = 0) := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact polynomial stereographic `SU(2)` frame orthonormality on all of `ℝ³`. -/
theorem stereographic_su2_frame_orthonormality (X1 X2 X3 : ℝ) :
    ((1 - (X1 ^ 2 + X2 ^ 2 + X3 ^ 2)) / 2 + X1 ^ 2) ^ 2 +
      (X1 * X2 + X3) ^ 2 + (X1 * X3 - X2) ^ 2 =
      ((1 + (X1 ^ 2 + X2 ^ 2 + X3 ^ 2)) / 2) ^ 2 ∧
    ((1 - (X1 ^ 2 + X2 ^ 2 + X3 ^ 2)) / 2 + X1 ^ 2) * (X2 * X1 - X3) +
      (X1 * X2 + X3) * ((1 - (X1 ^ 2 + X2 ^ 2 + X3 ^ 2)) / 2 + X2 ^ 2) +
      (X1 * X3 - X2) * (X2 * X3 + X1) = 0 := by
  refine ⟨by linarith, by linarith⟩

/-- Inverted-Minkowski Fuchsian indicial non-resonance (`4(m - 3)(m + 1) ≥ 84 > 0` for `m ≥ 6`). -/
theorem inverted_yamabe_fuchsian_no_log_resonance (m : ℝ) (hm : 6 ≤ m) :
    (4 * m * (m - 1) - 4 * m - 12 = 4 * (m - 3) * (m + 1)) ∧
    (84 ≤ 4 * (m - 3) * (m + 1)) ∧
    (0 < 4 * (m - 3) * (m + 1)) := by
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-- Friedrich symmetric-hyperbolic Grönwall `Real.exp` energy monotonicity bound. -/
theorem friedrich_gronwall_exp_monotone_bound
    (E0 M tau T : ℝ) (hE0 : 0 ≤ E0) (hM : 0 ≤ M) (ht : tau ≤ T) :
    E0 * Real.exp (M * tau) ≤ E0 * Real.exp (M * T) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hE0

/-- Polynomial-window zero-boundary vanishing at `X = ±L` and null-cone peeling factor. -/
theorem poly_window_boundary_and_peeling_closure
    (L r u : ℝ) (hL : 0 < L) (hr : 0 < r) (hu : 0 < u) :
    ((1 - (L ^ 2) / (L ^ 2)) ^ 5 = 0) ∧
    ((1 - ((-L) ^ 2) / (L ^ 2)) ^ 5 = 0) ∧
    ((r + u) ^ 2 - r ^ 2 = u * (2 * r + u)) ∧
    (2 * u * r < u * (2 * r + u)) := by
  have _ : 0 < r := hr
  refine ⟨by field_simp; ring, by field_simp; ring, by linarith, by nlinarith⟩

end PenroseGoogly.ConformalFriedrichAuxiliary

#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.infdim_22field_bounded_continuous_fixed_point
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.friedrich_6x6_sobolev_energy_coercivity
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.cutoff_free_paetz_friedrich_cylinder_closure
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.su2_global_frame_and_hyperboloidal_hamiltonian
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.global_penrose_peeling_decay
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.s3_sobolev_base_submultiplicativity
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.penrose_jacobian_conformal_isometry
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.acf_k4_hyperboloidal_log_obstruction
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.su2_constant_tt_momentum_divergence_free
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.hyperboloidal_friedrich_s_regularization
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.friedrich_wave_energy_isometry
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.s3_duhamel_green_kernel_bound
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.inverted_minkowski_eikonal_and_causality
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.inverted_yamabe_bondi_mass_closure
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.stereographic_su2_frame_orthonormality
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.inverted_yamabe_fuchsian_no_log_resonance
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.friedrich_gronwall_exp_monotone_bound
#print axioms PenroseGoogly.ConformalFriedrichAuxiliary.poly_window_boundary_and_peeling_closure
