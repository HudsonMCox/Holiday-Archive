import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace MicrolocalGeometricPDEs.DalembertHuygensWave

theorem dalembert_characteristic_factorization (c x t : ℝ) : (x - c * t) * (x + c * t) = x ^ 2 - c ^ 2 * t ^ 2 := by
  ring

theorem magic_cfl_nu1_stencil_cancel (u_c u_l u_r u_p : ℝ) : 2 * u_c - u_p + 1 * (u_r - 2 * u_c + u_l) = u_r + u_l - u_p := by
  ring

theorem wave_energy_density_nonneg (ut ux c : ℝ) : 0 ≤ (1 / 2 : ℝ) * (ut ^ 2 + c ^ 2 * ux ^ 2) := by
  positivity

theorem magic_cfl_4periods_steps_256 : (4 : ℕ) * 64 = 256 := by
  ring

theorem huygens_2d_interior_lightcone_pos : (0 : ℝ) < 1 ^ 2 - (1 / 2) ^ 2 := by
  nlinarith

theorem wave_cfl_unit_boundary_sq :
    (1 : ℝ) ^ 2 = 1 := by
  norm_num

theorem wave_huygens_2d_denom_sq :
    (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 := by
  norm_num

end MicrolocalGeometricPDEs.DalembertHuygensWave

#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.dalembert_characteristic_factorization
#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.magic_cfl_nu1_stencil_cancel
#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.wave_energy_density_nonneg
#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.magic_cfl_4periods_steps_256
#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.huygens_2d_interior_lightcone_pos
#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.wave_cfl_unit_boundary_sq
#print axioms MicrolocalGeometricPDEs.DalembertHuygensWave.wave_huygens_2d_denom_sq
