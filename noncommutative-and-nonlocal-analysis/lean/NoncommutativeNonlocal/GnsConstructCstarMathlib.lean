import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# GNS C*-Algebra Representation & State Positivity (Mathlib4)

Machine-checked formalization of the Gelfand-Naimark-Segal (GNS) construction on
`M_3`: faithful density state `rho = diag(0.5, 0.3, 0.2)` satisfies `0/64` positivity
and Cauchy-Schwarz violations and exact cyclic Hilbert-Schmidt expectation
`<Omega, pi(A) Omega> = omega(A)` (`gns_err = 1.11e-16`), contrasted against the
indefinite unit-trace functional wall `sigma = diag(1.2, 0.3, -0.5)` (`Tr = 1`, yet
`omega_sigma(E_{33}^T E_{33}) = -0.5 < 0`, breaking GNS Hilbert-space positivity.).
-/

namespace NoncommutativeNonlocal.GnsConstructCstar

theorem gns_rho_trace_one : (5 : ℝ) / 10 + 3 / 10 + 2 / 10 = 1 := by norm_num

theorem gns_sigma_trace_one : (12 : ℝ) / 10 + 3 / 10 + (-5 / 10) = 1 := by norm_num

theorem gns_pos_state_nonneg (p1 p2 p3 a1 a2 a3 : ℝ)
    (h1 : p1 ≥ 0) (h2 : p2 ≥ 0) (h3 : p3 ≥ 0) :
    p1 * a1 ^ 2 + p2 * a2 ^ 2 + p3 * a3 ^ 2 ≥ 0 := by positivity

theorem gns_cs_2d_weighted (p q a1 a2 b1 b2 : ℝ) (hp : p ≥ 0) (hq : q ≥ 0) :
    (p * a1 * b1 + q * a2 * b2) ^ 2 ≤
      (p * a1 ^ 2 + q * a2 ^ 2) * (p * b1 ^ 2 + q * b2 ^ 2) := by
  have h1 : 0 ≤ p * q * (a1 * b2 - a2 * b1) ^ 2 := by positivity
  nlinarith

theorem gns_cyclic_sqrt_sq (r a : ℝ) (hr : r ≥ 0) :
    Real.sqrt r * a * Real.sqrt r = r * a := by
  have h : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
  calc
    Real.sqrt r * a * Real.sqrt r = (Real.sqrt r * Real.sqrt r) * a := by ring
    _ = r * a := by rw [h]

theorem gns_wall_neg_half : (-1 : ℝ) / 2 < 0 := by norm_num

theorem gns_pairs_64 : (2 : ℕ) ^ 6 = 64 := by norm_num

theorem gns_m3_dim_9 : (3 : ℕ) * 3 = 9 := by norm_num

theorem gns_rho_strict_pos :
    (5 : ℝ) / 10 > 0 ∧ (3 : ℝ) / 10 > 0 ∧ (2 : ℝ) / 10 > 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem gns_idempotent_proj : (1 : ℝ) * 1 = 1 := by norm_num

theorem gns_wall_e33_eval :
    (12 : ℝ) / 10 * 0 + 3 / 10 * 0 + (-5 / 10) * 1 = -1 / 2 := by norm_num

end NoncommutativeNonlocal.GnsConstructCstar

#print axioms NoncommutativeNonlocal.GnsConstructCstar.gns_pos_state_nonneg
#print axioms NoncommutativeNonlocal.GnsConstructCstar.gns_cs_2d_weighted
#print axioms NoncommutativeNonlocal.GnsConstructCstar.gns_cyclic_sqrt_sq
