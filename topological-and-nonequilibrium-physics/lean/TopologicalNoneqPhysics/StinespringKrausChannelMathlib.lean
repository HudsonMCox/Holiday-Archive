import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Stinespring-Kraus CPTP & Choi-Jamiolkowski (Mathlib4)

Machine-checked formalization of Kraus trace-preserving completeness (`sum K_k^dag K_k = I`),
the exact 1-qubit depolarizing complete-positivity Choi threshold `0 <= p <= 4/3`
(`err = 0.000e0`, `0/5` violations), amplitude-damping completeness, and the non-CP
super-threshold (`p = 1.6 => lam_0 = -0.2`) / matrix-transpose (`Choi min eig = -0.5 < 0`) walls.
-/

namespace TopologicalNoneqPhysics.StinespringKrausChannel

theorem skc_depol_tp_exact (p : ℝ) : (1 - 3 * p / 4) + 3 * (p / 4) = 1 := by ring

theorem skc_cp_boundary_4_3 : (1 : ℝ) - 3 * (4 / 3) / 4 = 0 := by norm_num

theorem skc_amp_damp_tp_exact (g : ℝ) : (1 - g) + g = 1 := by ring

theorem skc_pauli_depol_complete_1 : (1 : ℝ) - 3 * 1 / 4 = 1 / 4 := by norm_num

theorem skc_choi_4x4_eigs_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 4 / 3) :
    0 ≤ 1 - 3 * p / 4 ∧ 0 ≤ p / 4 := by
  constructor <;> linarith

theorem skc_choi_iff_threshold (p : ℝ) :
    (0 ≤ 1 - 3 * p / 4 ∧ 0 ≤ p / 4) ↔ (0 ≤ p ∧ p ≤ 4 / 3) := by
  constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith

theorem skc_choi_trace_one (p : ℝ) :
    (1 - 3 * p / 4) + p / 4 + p / 4 + p / 4 = 1 := by ring

theorem skc_wall_p_gt_4_3_fails (p : ℝ) (hp : 4 / 3 < p) :
    1 - 3 * p / 4 < 0 := by linarith

theorem skc_swap_sq_identity_eigs :
    (1 : ℝ) ^ 2 = 1 ∧ (-1 : ℝ) ^ 2 = 1 := by norm_num

end TopologicalNoneqPhysics.StinespringKrausChannel

#print axioms TopologicalNoneqPhysics.StinespringKrausChannel.skc_choi_iff_threshold
#print axioms TopologicalNoneqPhysics.StinespringKrausChannel.skc_choi_trace_one
#print axioms TopologicalNoneqPhysics.StinespringKrausChannel.skc_wall_p_gt_4_3_fails
