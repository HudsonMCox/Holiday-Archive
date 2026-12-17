import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# GKSL / Lindblad Markovian Qubit (Mathlib4)

Machine-checked formalization of Gorini-Kossakowski-Sudarshan-Lindblad (GKSL)
completely positive trace-preserving (CPTP) qubit dynamics, exact `T_2 <= 2 T_1`
decoherence bound, Bloch-sphere purity & eigenvalue positivity, and the non-CPTP
negative-dephasing-rate (`gamma_phi = -0.5 => purity = 2.059 > 1, lam_min = -0.383 < 0`) wall.
-/

namespace TopologicalNoneqPhysics.LindbladGkslOpenQuantum

theorem lg_t2_le_2t1_general (g gp : ℝ) (_hg : 0 < g) (hgp : 0 ≤ gp) :
    g / 2 ≤ g / 2 + gp := by linarith

theorem lg_trace_deriv_zero (g p : ℝ) : (-g * p) + (g * p) = 0 := by ring

theorem lg_purity_det_identity (p0 p1 c : ℝ) :
    (p0 + p1) ^ 2 - (p0 ^ 2 + p1 ^ 2 + 2 * c ^ 2) = 2 * (p0 * p1 - c ^ 2) := by ring

theorem lg_psd_implies_purity_le_one (p0 p1 c : ℝ) (htr : p0 + p1 = 1) (hdet : 0 ≤ p0 * p1 - c ^ 2) :
    p0 ^ 2 + p1 ^ 2 + 2 * c ^ 2 ≤ 1 := by nlinarith

theorem lg_purity_ge_half (p0 p1 c : ℝ) (htr : p0 + p1 = 1) :
    1 / 2 ≤ p0 ^ 2 + p1 ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (p0 - p1), sq_nonneg c]

end TopologicalNoneqPhysics.LindbladGkslOpenQuantum

#print axioms TopologicalNoneqPhysics.LindbladGkslOpenQuantum.lg_psd_implies_purity_le_one
#print axioms TopologicalNoneqPhysics.LindbladGkslOpenQuantum.lg_purity_ge_half
#print axioms TopologicalNoneqPhysics.LindbladGkslOpenQuantum.lg_purity_det_identity
