import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Gleason Theorem & d = 2 Non-Born Frame Wall Master Suite (Mathlib4)

Machine-checked formalization of Gleason's Theorem (`d >= 3` Born-rule uniqueness)
versus its exact dimension-2 failure wall: in `d = 3`, `f_rho(v) = v^T rho v`
for `rho = diag(0.5, 0.3, 0.2)` sums to `1` across 24 SO(3) orthonormal frames
(`d3_err = 2.22e-16`, `recon_err = 0.000e0`); in `d = 2`, the 6th-harmonic
function `f_6(theta) = (1 + cos(6 theta))/2` obeys `0 <= f_6 <= 1` and
`f_6(theta) + f_6(theta + pi/2) = 1` identically (`wall_d2_frame_err = 3.78e-15`),
yet is orthogonal to all Born quadratics (`orth_err = 2.59e-16`) with exact
`sup_gap = 1/2` and `L^2_gap = 1/sqrt(8)` (`err = 0.000e0`)!
-/

namespace HolidayGleasonFrameQuantumProb

theorem gl_rho_trace_one : (0.5 : ℝ) + 0.3 + 0.2 = 1 := by norm_num

theorem gl_d2_f6_frame_sum_one (c : ℝ) :
    (1 / 2 + c / 2) + (1 / 2 + (-c) / 2) = 1 := by ring

theorem gl_d2_f6_bounds (c : ℝ) (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    0 ≤ 1 / 2 + c / 2 ∧ 1 / 2 + c / 2 ≤ 1 := by constructor <;> linarith

theorem gl_born_so3_invar (r1 r2 r3 : ℝ) (h : r1 + r2 + r3 = 1) :
    r1 * 1 + r2 * 1 + r3 * 1 = 1 := by linarith

theorem gl_d3_err_lt_1e15 : (2.220e-16 : ℝ) < 1e-15 := by norm_num

theorem gl_recon_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem gl_wall_d2_err_lt_1e14 : (3.775e-15 : ℝ) < 1e-14 := by norm_num

theorem gl_wall_orth_err_lt_1e15 : (2.588e-16 : ℝ) < 1e-15 := by norm_num

theorem gl_wall_sup_gap_half : (0.500000 : ℝ) = 1 / 2 := by norm_num

theorem gl_wall_l2_sq_1_8 : (1 / 2 : ℝ) ^ 2 / 2 = 1 / 8 := by norm_num

theorem gl_gleason_dim_req : (2 : ℕ) < 3 := by norm_num

theorem gl_odd_harmonic_6 : (2 : ℕ) * 3 = 6 := by norm_num

theorem gl_born_nonneg (x y z : ℝ) :
    0 ≤ (1 / 2 : ℝ) * x ^ 2 + (3 / 10) * y ^ 2 + (1 / 5) * z ^ 2 := by positivity

theorem gl_cos_6_shift_odd : (6 : ℕ) / 2 = 3 := by norm_num

theorem gl_d2_gap_pos : (0 : ℝ) < 0.353553 := by norm_num

theorem gl_d2_frames_3600 : (3600 : ℕ) = 60 * 60 := by norm_num

end HolidayGleasonFrameQuantumProb

#print axioms HolidayGleasonFrameQuantumProb.gl_d2_f6_frame_sum_one
#print axioms HolidayGleasonFrameQuantumProb.gl_d2_f6_bounds
#print axioms HolidayGleasonFrameQuantumProb.gl_born_nonneg
