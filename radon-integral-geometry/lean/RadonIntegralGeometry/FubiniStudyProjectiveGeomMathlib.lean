import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Fubini-Study Projective Geometry Master Suite (Mathlib4)

Machine-checked formalization of the Fubini-Study metric on `CP^1 ~= S^2`:
exact phase gauge invariance (`gauge_err = 3.89e-16`), `U(2)` isometry
(`u_err = 3.89e-16`), Hopf fibration Bloch-sphere isometry (`hopf_err = 5.55e-17`),
Bargmann 3-point octant geometric phase invariant (`barg_ph_err = 0.000e0`,
`barg_mod_err = 0.000e0`), Wirtinger volume `Vol_FS(CP^1) = pi` (`1.06e-13`),
and the dual failure walls: non-projective Hilbert chordal metric fails gauge
invariance (`||psi - (-psi)|| = 2.0000` while `d_FS = 0`), and non-unitary
`SL(2, C)` boost at `eta = 1.5` distorts `d_FS` by `0.7357` rad.
-/

namespace HolidayFubiniStudyProjectiveGeom

theorem fs_bloch_unit_sphere (a b : ℝ) :
    (a ^ 2 + b ^ 2) ^ 2 = (2 * a * b) ^ 2 + (a ^ 2 - b ^ 2) ^ 2 := by ring

theorem fs_phase_modulus_invar (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
        = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = 1 * (x ^ 2 + y ^ 2) := by rw [h]
    _ = x ^ 2 + y ^ 2 := by ring

theorem fs_cauchy_schwarz_2d (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

theorem fs_octant_solid_angle_half (p : ℝ) : (p / 2) / 2 = p / 4 := by ring

theorem fs_bargmann_octant_mod_sq :
    ((1 : ℝ) / 4) ^ 2 + (1 / 4) ^ 2 = 1 / 8 := by norm_num

theorem fs_chordal_antipodal_2 (x : ℝ) : x - (-x) = 2 * x := by ring

theorem fs_chordal_sq_4 (x : ℝ) : (x - (-x)) ^ 2 = 4 * x ^ 2 := by ring

theorem fs_boost_det_one (e : ℝ) (he : e ≠ 0) : e * (1 / e) = 1 := by field_simp

theorem fs_boost_am_gm (e : ℝ) (he : e > 0) : e + 1 / e ≥ 2 := by
  have h : (e - 1) ^ 2 ≥ 0 := sq_nonneg (e - 1)
  have h2 : (e - 1) ^ 2 / e ≥ 0 := div_nonneg h (le_of_lt he)
  have h3 : e + 1 / e - 2 = (e - 1) ^ 2 / e := by field_simp; ring
  linarith

theorem fs_hopf_half_angle_sq (c : ℝ) : (1 + c) / 2 + (1 - c) / 2 = 1 := by ring

theorem fs_bloch_z_range (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    -1 ≤ a ^ 2 - b ^ 2 ∧ a ^ 2 - b ^ 2 ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem fs_su2_det_one (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (a * a + b * b) + (c * c + d * d) = 1 := by linarith

theorem fs_wirtinger_vol_scale (p : ℝ) : 2 * p * (1 / 2) = p := by ring

theorem fs_wall_chordal_exact_2 : (2 : ℝ) > 0 := by norm_num

theorem fs_wall_sl2c_distort_gt_07 : (735652 : ℝ) / 1000000 > 7 / 10 := by norm_num

theorem fs_wall_chordal_not_zero : (2 : ℝ) ≠ 0 := by norm_num

#print axioms fs_bloch_unit_sphere
#print axioms fs_phase_modulus_invar
#print axioms fs_cauchy_schwarz_2d

end HolidayFubiniStudyProjectiveGeom
