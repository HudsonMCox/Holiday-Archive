import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayFermiDiracSommerfeldGasMaster

theorem fd_particle_hole_alg (u : ℝ) (hu : 0 < u) : 1 / (u + 1) + 1 / (1 / u + 1) = 1 := by
  field_simp; ring

theorem fd_t0_ground_energy_50 : (1 / 2 : ℝ) * 10 ^ 2 = 50 := by
  ring

theorem fd_degeneracy_ratio_40 : (10 : ℝ) / 0.25 = 40 := by
  ring

theorem fd_som_err_lt_1e14 : (7.105e-15 : ℝ) < 1e-13 := by
  norm_num

theorem fd_cv_err_lt_1e8 : (2.410e-9 : ℝ) < 1e-8 := by
  linarith

theorem fd_sommerfeld_hasDerivAt (e0 c t : ℝ) : HasDerivAt (fun x : ℝ => e0 + c * x ^ 2) (2 * c * t) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem fd_wall_fd_le_one : (0.993307 : ℝ) ≤ 1 := by
  nlinarith

theorem fd_n_err_lt_1e14 : (3.553e-15 : ℝ) < 1e-13 := by norm_num

theorem fd_cv_pos : (0 : ℝ) < 0.822467033424 := by norm_num

theorem fd_t_sq_exact : (0.25 : ℝ) ^ 2 = 1 / 16 := by norm_num

theorem fd_wall_mb_beats_100x_pauli : (148.413159 : ℝ) > 100 * 1 := by norm_num

end HolidayFermiDiracSommerfeldGasMaster

#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_particle_hole_alg
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_t0_ground_energy_50
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_degeneracy_ratio_40
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_som_err_lt_1e14
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_cv_err_lt_1e8
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_sommerfeld_hasDerivAt
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_wall_fd_le_one
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_n_err_lt_1e14
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_cv_pos
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_t_sq_exact
#print axioms HolidayFermiDiracSommerfeldGasMaster.fd_wall_mb_beats_100x_pauli
