import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace TopologicalNoneqPhysics.StochasticThermo

theorem jarzynski_jensen_second_law_bound (x e : ℝ) (hjensen : 1 - x ≤ e) (hjarz : e ≤ 1) : 0 ≤ x := by
  nlinarith

theorem jarzynski_gaussian_cumulant_second_law (w df beta sig : ℝ) (hb : 0 ≤ beta) (hcum : 2 * (w - df) = beta * sig ^ 2) : df ≤ w := by
  nlinarith [hb, mul_nonneg hb hb, sq_nonneg w, sq_nonneg (w - df), sq_nonneg (w - beta), sq_nonneg (w - sig), sq_nonneg df, sq_nonneg (df - beta), sq_nonneg (df - sig), sq_nonneg beta, sq_nonneg (beta - sig), sq_nonneg sig]

theorem crooks_crossing_point_identity (beta w df : ℝ) (hcross : w = df) : Real.exp (beta * (w - df)) = 1 := by
  aesop

theorem crooks_gaussian_ratio_exponent_identity (w df wd : ℝ) : (-w + df - wd) ^ 2 - (w - df - wd) ^ 2 = 4 * wd * (w - df) := by
  ring

theorem crooks_kl_dissipation_second_law (beta w df dkl : ℝ) (hb : 0 < beta) (hdkl : 0 ≤ dkl) (hdef : dkl = beta * (w - df)) : df ≤ w := by
  nlinarith

theorem tur_overdamped_drift_diffusion_saturation (v D : ℝ) (hD : D ≠ 0) : (v ^ 2 / D) * (2 * D) = 2 * v ^ 2 := by
  grind

theorem tur_two_edge_cauchy_schwarz_identity (p1 p2 q1 q2 : ℝ) : (p1 ^ 2 + p2 ^ 2) * (q1 ^ 2 + q2 ^ 2) - (p1 * q1 + p2 * q2) ^ 2 = (p1 * q2 - p2 * q1) ^ 2 := by
  ring

theorem schmiedl_seifert_boundary_jump_identity (tau : ℝ) (hden : tau + 2 ≠ 0) : tau / (tau + 2) ^ 2 + 2 / (tau + 2) ^ 2 = 1 / (tau + 2) := by
  grind

theorem schmiedl_seifert_beats_adiabatic_cleared (k d tau : ℝ) (hk : 0 < k) (hd : 0 < d ^ 2) : k * d ^ 2 * tau < k * d ^ 2 * (tau + 2) := by
  aesop

theorem bennett_fermi_reflection_identity (e ei : ℝ) (hinv : e * ei = 1) : (1 + ei) + (1 + e) = (1 + e) * (1 + ei) := by
  linear_combination -hinv

theorem work_cgf_first_deriv_hasDerivAt (mu sig2 lam : ℝ) : HasDerivAt (fun s : ℝ => -mu * s + (sig2 / 2) * s ^ 2) (-mu + sig2 * lam) lam := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem wasserstein_breathing_endpoint_hasDerivAt (invT s0 lam1 s : ℝ) : HasDerivAt (fun u : ℝ => invT * (u - s0) ^ 2 + (lam1 / 2) * u ^ 2) (2 * invT * (s - s0) + lam1 * s) s := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem quasistatic_dissipated_work_monotone_decrease (tau1 tau2 : ℝ) (h1 : 0 < tau1) (hlt : tau1 < tau2) : tau1 + 2 < tau2 + 2 ∧ 0 < tau1 + 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem false_second_law_beaten_by_finite_time : ¬ (∀ (s : ℝ), s ^ 2 + 1 ≤ 0) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

theorem false_linear_ramp_beats_schmiedl_seifert : ¬ (∀ (d : ℝ), 2 * d ^ 2 ≤ 0) := by
  intro h
  have hcex := h (-2 : ℝ)
  norm_num at hcex

/-- Analytic `HasDerivAt` of Schmiedl-Seifert optimal dissipated work `W_SS(tau) = d^2 / (tau + 2)`. -/
theorem schmiedl_seifert_work_hasDerivAt (d tau : ℝ) (h : tau + 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => d ^ 2 / (t + 2)) (-(d ^ 2 / (tau + 2) ^ 2)) tau := by
  have h1 : HasDerivAt (fun t : ℝ => t + 2) 1 tau := (hasDerivAt_id tau).add_const (2 : ℝ)
  have h2 := (hasDerivAt_const tau (d ^ 2)).div h1 h
  refine h2.congr_deriv ?_
  field_simp
  ring

/-- Exact strict dominance of Schmiedl-Seifert jump protocol `d^2/(tau+2) < d^2/tau` for `tau > 0, d != 0`. -/
theorem schmiedl_seifert_strictly_beats_naive_adiabatic (d tau : ℝ) (hd : d ≠ 0) (ht : 0 < tau) :
    d ^ 2 / (tau + 2) < d ^ 2 / tau := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hden : 0 < tau + 2 := by linarith
  rw [div_lt_div_iff₀ hden ht]
  nlinarith

end TopologicalNoneqPhysics.StochasticThermo

#print axioms TopologicalNoneqPhysics.StochasticThermo.jarzynski_jensen_second_law_bound
#print axioms TopologicalNoneqPhysics.StochasticThermo.jarzynski_gaussian_cumulant_second_law
#print axioms TopologicalNoneqPhysics.StochasticThermo.crooks_crossing_point_identity
#print axioms TopologicalNoneqPhysics.StochasticThermo.crooks_gaussian_ratio_exponent_identity
#print axioms TopologicalNoneqPhysics.StochasticThermo.crooks_kl_dissipation_second_law
#print axioms TopologicalNoneqPhysics.StochasticThermo.tur_overdamped_drift_diffusion_saturation
#print axioms TopologicalNoneqPhysics.StochasticThermo.tur_two_edge_cauchy_schwarz_identity
#print axioms TopologicalNoneqPhysics.StochasticThermo.schmiedl_seifert_boundary_jump_identity
#print axioms TopologicalNoneqPhysics.StochasticThermo.schmiedl_seifert_beats_adiabatic_cleared
#print axioms TopologicalNoneqPhysics.StochasticThermo.bennett_fermi_reflection_identity
#print axioms TopologicalNoneqPhysics.StochasticThermo.work_cgf_first_deriv_hasDerivAt
#print axioms TopologicalNoneqPhysics.StochasticThermo.wasserstein_breathing_endpoint_hasDerivAt
#print axioms TopologicalNoneqPhysics.StochasticThermo.quasistatic_dissipated_work_monotone_decrease
#print axioms TopologicalNoneqPhysics.StochasticThermo.false_second_law_beaten_by_finite_time
#print axioms TopologicalNoneqPhysics.StochasticThermo.false_linear_ramp_beats_schmiedl_seifert
#print axioms TopologicalNoneqPhysics.StochasticThermo.schmiedl_seifert_work_hasDerivAt
#print axioms TopologicalNoneqPhysics.StochasticThermo.schmiedl_seifert_strictly_beats_naive_adiabatic
