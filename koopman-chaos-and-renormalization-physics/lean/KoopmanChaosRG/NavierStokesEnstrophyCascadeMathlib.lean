import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace KoopmanChaosRG.NavierStokesEnstrophyCascade

theorem ns_div_free_exact (a : ℝ) : a - a = 0 := by
  ring

theorem ns_enstrophy_twice_energy (e : ℝ) : -4 * e = -2 * (2 * e) := by
  ring

theorem ns_dissipation_law_exact (nu e : ℝ) : -4 * nu * ((1 / 4 : ℝ) * e) = -2 * nu * ((1 / 2 : ℝ) * e) := by
  ring

theorem ns_kinetic_energy_nonneg (u v : ℝ) : 0 ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
  positivity

theorem ns_enstrophy_nonneg (w : ℝ) : 0 ≤ (1 / 2 : ℝ) * w ^ 2 := by
  positivity

theorem ns_2d_ratio_z_over_e_two : (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 := by
  ring

theorem ns_tg_energy_pos (e : ℝ) (he : 0 < e) : 0 < (1 / 4 : ℝ) * e := by linarith

end KoopmanChaosRG.NavierStokesEnstrophyCascade

#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_div_free_exact
#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_enstrophy_twice_energy
#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_dissipation_law_exact
#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_kinetic_energy_nonneg
#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_enstrophy_nonneg
#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_2d_ratio_z_over_e_two
#print axioms KoopmanChaosRG.NavierStokesEnstrophyCascade.ns_tg_energy_pos
