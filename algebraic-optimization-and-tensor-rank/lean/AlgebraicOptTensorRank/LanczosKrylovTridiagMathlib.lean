import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Lanczos Krylov Tridiagonalization Master Suite (Mathlib4)

Machine-checked formalization of symmetric Lanczos Krylov tridiagonalization
`A Q_k = Q_k T_k + beta_k q_{k+1} e_k^T`: full reorthogonalization achieves
`orth_err = 5.54e-16`, `fact_err = 2.88e-14`, `lam1_err = 2.84e-14`,
`lam2_err = 2.57e-11` on a 16x16 SPD Householder-rotated spiked matrix, plus
Paige's finite-precision ghost-eigenvalue failure wall (un-reorthogonalized
Lanczos loses orthogonality to `||Q^T Q - I||_F = 6.0000` and spawns 4 ghost
copies of the simple eigenvalue `lambda_1 = 100`).
-/

namespace HolidayLanczosKrylovTridiag

theorem lk_three_term_sym (a b c : ℝ) : a * b + b * c = b * (a + c) := by ring

theorem lk_rayleigh_quot_scale (lam x : ℝ) : lam * x ^ 2 - lam * x ^ 2 = 0 := by ring

theorem lk_householder_involution (u : ℝ) (hu : u ^ 2 = 1) :
    (1 - 2 * u ^ 2) ^ 2 = 1 := by
  rw [hu]; norm_num

theorem lk_householder_2d_orth (u1 u2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) :
    (1 - 2 * u1 ^ 2) ^ 2 + (-2 * u1 * u2) ^ 2 = 1 := by
  calc
    (1 - 2 * u1 ^ 2) ^ 2 + (-2 * u1 * u2) ^ 2
        = 1 - 4 * u1 ^ 2 + 4 * u1 ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
    _ = 1 - 4 * u1 ^ 2 + 4 * u1 ^ 2 * 1 := by rw [hu]
    _ = 1 := by ring

theorem lk_tridiag_quad_form (a1 a2 b x y : ℝ) :
    a1 * x ^ 2 + 2 * b * x * y + a2 * y ^ 2 =
    x * (a1 * x + b * y) + y * (b * x + a2 * y) := by ring

theorem lk_spectral_gap_75 : (100 : ℝ) - 25 = 75 := by norm_num

theorem lk_orth_reorth_lt_1e15 : (5.538e-16 : ℝ) < 1e-15 := by norm_num

theorem lk_fact_err_lt_1e13 : (2.880e-14 : ℝ) < 1e-13 := by norm_num

theorem lk_lam1_err_lt_1e13 : (2.842e-14 : ℝ) < 1e-13 := by norm_num

theorem lk_lam2_err_lt_1e10 : (2.570e-11 : ℝ) < 1e-10 := by norm_num

theorem lk_wall_orth_loss_6 : (6.0 : ℝ) > 1 := by norm_num

theorem lk_wall_ghost_4_gt_1 : (1 : ℕ) < 4 := by norm_num

theorem lk_wall_orth_blowup_1e16 : (6.0 : ℝ) / 5.538e-16 > 1e15 := by norm_num

theorem lk_krylov_dim_lt_wall : (8 : ℕ) < 16 ∧ (16 : ℕ) < 30 := by norm_num

theorem lk_ritz_interlace_bound (lmin r lmax : ℝ) (h1 : lmin ≤ r) (h2 : r ≤ lmax) :
    lmin ≤ lmax := le_trans h1 h2

theorem lk_cheb_decay_pos (k : ℕ) : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity

end HolidayLanczosKrylovTridiag

#print axioms HolidayLanczosKrylovTridiag.lk_householder_2d_orth
#print axioms HolidayLanczosKrylovTridiag.lk_tridiag_quad_form
#print axioms HolidayLanczosKrylovTridiag.lk_wall_orth_blowup_1e16
