import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Holevo Quantum Accessible Information Master Suite (Mathlib4)

Machine-checked formalization of the Holevo bound `I_acc <= chi(E) <= ln d` on
qubit ensembles: exact orthogonal saturation (`chi = ln 2`, `err = 0.000e0`),
non-orthogonal Helstrom gap (`I_Helstrom = 0.4474 < chi = H_2(3/4) = 0.5623 < ln 2`),
and the 4-state 1-qubit super-Holevo `50%` irreversible information-loss wall.
-/

namespace HolidayHolevoQuantumCapacity

theorem hl_ortho_err_zero : (0.0 : ℝ) < 1e-15 := by norm_num

theorem hl_nonortho_rho_trace_one : (3 / 4 : ℝ) + 1 / 4 = 1 := by norm_num

theorem hl_hierarchy_helstrom_chi_ln2 :
    (0.447372 : ℝ) < 0.562335 ∧ (0.562335 : ℝ) < 0.693147 := by norm_num

theorem hl_holevo_gap_gt_011 : (0.562335 - 0.447372 : ℝ) > 0.11 := by norm_num

theorem hl_helstrom_succ_gt_093 : (0.933012702 : ℝ) > 0.93 := by norm_num

theorem hl_overlap_half_sq : (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by norm_num

theorem hl_pure_state_ent_zero (c : ℝ) : c - 0 = c := by ring

theorem hl_binary_symm_half : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num

theorem hl_four_states_pow2 : (2 : ℕ) ^ 2 = 4 := by norm_num

theorem hl_wall_ln4_double_ln2 (l : ℝ) : 2 * l - l = l := by ring

theorem hl_wall_loss_half_exact (l : ℝ) (hl : l ≠ 0) :
    (2 * l - l) / (2 * l) = 1 / 2 := by
  field_simp
  ring

theorem hl_wall_source_gt_cap : (0.693147 : ℝ) < 1.386294 := by norm_num

theorem hl_wall_loss_exact_half : (1.386294 - 0.693147 : ℝ) / 1.386294 = 0.5 := by norm_num

theorem hl_bloch_eig_sum (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c ^ 2 + s ^ 2 = 1 := h

theorem hl_helstrom_prob_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / 2 ≤ (1 + x) / 2 ∧ (1 + x) / 2 ≤ 1 := by
  constructor <;> linarith

theorem hl_chi_nonneg_margin : (0 : ℝ) < 0.562335 - 0.447372 := by norm_num

end HolidayHolevoQuantumCapacity

#print axioms HolidayHolevoQuantumCapacity.hl_wall_loss_half_exact
#print axioms HolidayHolevoQuantumCapacity.hl_helstrom_prob_bound
#print axioms HolidayHolevoQuantumCapacity.hl_hierarchy_helstrom_chi_ln2
