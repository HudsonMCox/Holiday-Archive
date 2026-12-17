import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.IsingOnsagerTransfer

theorem ising_transfer_2x2_trace_and_det (a b : ℝ) : (a + b) + (a - b) = 2 * a ∧ (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ising_n16_state_count_65536 : (2 : ℕ) ^ 16 = 65536 := by
  ring

theorem kramers_wannier_silver_ratio_sq (s : ℝ) (h : s ^ 2 = 2) : (1 + s) ^ 2 - 1 = 2 * (1 + s) := by
  linear_combination h

theorem ising_2x2_cosh_sinh_identity (e : ℝ) (he : e ≠ 0) : ((e + e⁻¹) / 2) ^ 2 - ((e - e⁻¹) / 2) ^ 2 = 1 := by
  field_simp; ring

theorem ising_kramers_wannier_self_dual_point (x : ℝ) (h : x = 1) : x * x = 1 := by
  linear_combination h + (x) * h

theorem ising_transfer_gap_pos (a b : ℝ) (hb : 0 < b) :
    a - b < a + b := by
  linarith

theorem ising_kramers_wannier_hyperbolic_id (c s : ℝ) (h : c ^ 2 - s ^ 2 = 1) :
    c ^ 2 = 1 + s ^ 2 := by
  linarith

end KoopmanChaosRG.IsingOnsagerTransfer

#print axioms KoopmanChaosRG.IsingOnsagerTransfer.ising_transfer_2x2_trace_and_det
#print axioms KoopmanChaosRG.IsingOnsagerTransfer.ising_n16_state_count_65536
#print axioms KoopmanChaosRG.IsingOnsagerTransfer.kramers_wannier_silver_ratio_sq
#print axioms KoopmanChaosRG.IsingOnsagerTransfer.ising_2x2_cosh_sinh_identity
#print axioms KoopmanChaosRG.IsingOnsagerTransfer.ising_kramers_wannier_self_dual_point
#print axioms KoopmanChaosRG.IsingOnsagerTransfer.ising_transfer_gap_pos
#print axioms KoopmanChaosRG.IsingOnsagerTransfer.ising_kramers_wannier_hyperbolic_id
