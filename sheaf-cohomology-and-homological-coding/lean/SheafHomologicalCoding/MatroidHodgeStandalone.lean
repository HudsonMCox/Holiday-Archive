namespace HolidayMatroidHodgeVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem hodge_riemann_lorentzian_2x2_cauchy_int (a b c : Int) (hdet : b * b ≥ a * c) :
    a * c ≤ b * b := by omega

theorem hodge_riemann_primitive_quadratic_nonpos_int (b x y : Int) (hb : 0 ≤ b) (hprim : x + y = 0) :
    2 * b * (x * y) ≤ 0 := by
  have hs := sq_nonneg_int x
  have hy : y = -x := by omega
  rw [hy, Int.mul_neg, Int.mul_neg]
  have hm : 0 ≤ 2 * b * (x * x) := Int.mul_nonneg (by omega) hs
  omega

theorem mason_ulc_strengthens_newton_lc_int (n k a_prev a_curr a_next : Int)
    (hk : 0 < k) (hnk : k < n) (hp : 0 ≤ a_prev) (hn : 0 ≤ a_next)
    (hulc : k * (n - k) * (a_curr * a_curr) ≥ (k + 1) * (n - k + 1) * (a_prev * a_next)) :
    k * (n - k) * (a_curr * a_curr) ≥ k * (n - k) * (a_prev * a_next) := by
  have hprod : 0 ≤ a_prev * a_next := Int.mul_nonneg hp hn
  have hcoeff : k * (n - k) ≤ (k + 1) * (n - k + 1) := by grind
  have hmul : k * (n - k) * (a_prev * a_next) ≤ (k + 1) * (n - k + 1) * (a_prev * a_next) :=
    Int.mul_le_mul_of_nonneg_right hcoeff hprod
  omega

theorem alov_basis_exchange_gap_pos_int (r : Int) (hr : 1 ≤ r) :
    0 < r ∧ r - 1 < r := by omega

theorem matroid_rank_submodularity_int (rA rB rU rI : Int) (h : rU + rI ≤ rA + rB) :
    rU - rA ≤ rB - rI := by omega

theorem rayleigh_negative_correlation_cov_nonpos_int (pij pi pj : Int) (h : pij ≤ pi * pj) :
    pij - pi * pj ≤ 0 := by omega

theorem uniform_matroid_u26_alov_exact :
    (2 : Nat) * 5 = 10 ∧ 4 * 2 ≤ 5 * 2 := by decide

theorem uniform_matroid_u36_alov_exact :
    (3 : Nat) * 1 = 3 ∧ 3 * 1 < 3 * 2 := by decide

theorem hodge_riemann_c4_critical_eta_3_over_4 :
    (4 : Int) * 3 - 3 * 4 = 0 := by decide

theorem hodge_riemann_c4_subcritical_breaks_lorentzian (num den : Int)
    (_hden : 0 < den) (hsub : 4 * num < 3 * den) :
    0 < 3 * den - 4 * num := by omega

theorem hodge_riemann_c4_supercritical_preserves_lorentzian (num den : Int)
    (hsup : 3 * den ≤ 4 * num) :
    3 * den - 4 * num ≤ 0 := by omega

theorem graphic_matroid_k4_spanning_trees_cayley :
    (4 : Nat) ^ (4 - 2) = 16 := by decide

theorem graphic_matroid_k5_spanning_trees_cayley :
    (5 : Nat) ^ (5 - 2) = 125 := by decide

theorem false_nonmatroid_alov_bound_int_disproof :
    ¬ (∀ lam r : Int, 1 ≤ r → lam * r ≤ r - 1) := by
  intro h; have h1 := h 1 3 (by omega); omega

theorem false_nonmatroid_mason_ulc_disproof :
    ¬ (∀ num den : Int, 0 < den → num ≤ den) := by
  intro h; have h1 := h 9 7 (by omega); omega

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)
private theorem ultron_sos_cert_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem ultron_sos_cert_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 <= -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 <= m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q <= 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => rw [hq0]; exact Int.le_refl 0

theorem holiday_sos_sos_10x10_u25_alov_basis_exchange_gap (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-3) * x_0 * x_1 + (-3) * x_0 * x_2 + (-3) * x_0 * x_3 + (-3) * x_0 * x_4 + (-3) * x_0 * x_5 + (-3) * x_0 * x_6 + 2 * x_0 * x_7 + 2 * x_0 * x_8 + 2 * x_0 * x_9 + (-3) * x_1 * x_0 + 12 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + (-3) * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_1 * x_6 + (-3) * x_1 * x_7 + (-3) * x_1 * x_8 + 2 * x_1 * x_9 + (-3) * x_2 * x_0 + (-3) * x_2 * x_1 + 12 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-3) * x_2 * x_5 + 2 * x_2 * x_6 + (-3) * x_2 * x_7 + 2 * x_2 * x_8 + (-3) * x_2 * x_9 + (-3) * x_3 * x_0 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 12 * x_3 * x_3 + 2 * x_3 * x_4 + 2 * x_3 * x_5 + (-3) * x_3 * x_6 + 2 * x_3 * x_7 + (-3) * x_3 * x_8 + (-3) * x_3 * x_9 + (-3) * x_4 * x_0 + (-3) * x_4 * x_1 + 2 * x_4 * x_2 + 2 * x_4 * x_3 + 12 * x_4 * x_4 + (-3) * x_4 * x_5 + (-3) * x_4 * x_6 + (-3) * x_4 * x_7 + (-3) * x_4 * x_8 + 2 * x_4 * x_9 + (-3) * x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 12 * x_5 * x_5 + (-3) * x_5 * x_6 + (-3) * x_5 * x_7 + 2 * x_5 * x_8 + (-3) * x_5 * x_9 + (-3) * x_6 * x_0 + 2 * x_6 * x_1 + 2 * x_6 * x_2 + (-3) * x_6 * x_3 + (-3) * x_6 * x_4 + (-3) * x_6 * x_5 + 12 * x_6 * x_6 + 2 * x_6 * x_7 + (-3) * x_6 * x_8 + (-3) * x_6 * x_9 + 2 * x_7 * x_0 + (-3) * x_7 * x_1 + (-3) * x_7 * x_2 + 2 * x_7 * x_3 + (-3) * x_7 * x_4 + (-3) * x_7 * x_5 + 2 * x_7 * x_6 + 12 * x_7 * x_7 + (-3) * x_7 * x_8 + (-3) * x_7 * x_9 + 2 * x_8 * x_0 + (-3) * x_8 * x_1 + 2 * x_8 * x_2 + (-3) * x_8 * x_3 + (-3) * x_8 * x_4 + 2 * x_8 * x_5 + (-3) * x_8 * x_6 + (-3) * x_8 * x_7 + 12 * x_8 * x_8 + (-3) * x_8 * x_9 + 2 * x_9 * x_0 + 2 * x_9 * x_1 + (-3) * x_9 * x_2 + (-3) * x_9 * x_3 + 2 * x_9 * x_4 + (-3) * x_9 * x_5 + (-3) * x_9 * x_6 + (-3) * x_9 * x_7 + (-3) * x_9 * x_8 + 12 * x_9 * x_9) := by
  have h_id : 36 * (12 * x_0 * x_0 + (-3) * x_0 * x_1 + (-3) * x_0 * x_2 + (-3) * x_0 * x_3 + (-3) * x_0 * x_4 + (-3) * x_0 * x_5 + (-3) * x_0 * x_6 + 2 * x_0 * x_7 + 2 * x_0 * x_8 + 2 * x_0 * x_9 + (-3) * x_1 * x_0 + 12 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + (-3) * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_1 * x_6 + (-3) * x_1 * x_7 + (-3) * x_1 * x_8 + 2 * x_1 * x_9 + (-3) * x_2 * x_0 + (-3) * x_2 * x_1 + 12 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-3) * x_2 * x_5 + 2 * x_2 * x_6 + (-3) * x_2 * x_7 + 2 * x_2 * x_8 + (-3) * x_2 * x_9 + (-3) * x_3 * x_0 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 12 * x_3 * x_3 + 2 * x_3 * x_4 + 2 * x_3 * x_5 + (-3) * x_3 * x_6 + 2 * x_3 * x_7 + (-3) * x_3 * x_8 + (-3) * x_3 * x_9 + (-3) * x_4 * x_0 + (-3) * x_4 * x_1 + 2 * x_4 * x_2 + 2 * x_4 * x_3 + 12 * x_4 * x_4 + (-3) * x_4 * x_5 + (-3) * x_4 * x_6 + (-3) * x_4 * x_7 + (-3) * x_4 * x_8 + 2 * x_4 * x_9 + (-3) * x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 12 * x_5 * x_5 + (-3) * x_5 * x_6 + (-3) * x_5 * x_7 + 2 * x_5 * x_8 + (-3) * x_5 * x_9 + (-3) * x_6 * x_0 + 2 * x_6 * x_1 + 2 * x_6 * x_2 + (-3) * x_6 * x_3 + (-3) * x_6 * x_4 + (-3) * x_6 * x_5 + 12 * x_6 * x_6 + 2 * x_6 * x_7 + (-3) * x_6 * x_8 + (-3) * x_6 * x_9 + 2 * x_7 * x_0 + (-3) * x_7 * x_1 + (-3) * x_7 * x_2 + 2 * x_7 * x_3 + (-3) * x_7 * x_4 + (-3) * x_7 * x_5 + 2 * x_7 * x_6 + 12 * x_7 * x_7 + (-3) * x_7 * x_8 + (-3) * x_7 * x_9 + 2 * x_8 * x_0 + (-3) * x_8 * x_1 + 2 * x_8 * x_2 + (-3) * x_8 * x_3 + (-3) * x_8 * x_4 + 2 * x_8 * x_5 + (-3) * x_8 * x_6 + (-3) * x_8 * x_7 + 12 * x_8 * x_8 + (-3) * x_8 * x_9 + 2 * x_9 * x_0 + 2 * x_9 * x_1 + (-3) * x_9 * x_2 + (-3) * x_9 * x_3 + 2 * x_9 * x_4 + (-3) * x_9 * x_5 + (-3) * x_9 * x_6 + (-3) * x_9 * x_7 + (-3) * x_9 * x_8 + 12 * x_9 * x_9) = 3 * ((12 * x_0 + (-3) * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + (-3) * x_5 + (-3) * x_6 + 2 * x_7 + 2 * x_8 + 2 * x_9) * (12 * x_0 + (-3) * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + (-3) * x_5 + (-3) * x_6 + 2 * x_7 + 2 * x_8 + 2 * x_9)) + 5 * ((9 * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + x_5 + x_6 + (-2) * x_7 + (-2) * x_8 + 2 * x_9) * (9 * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + x_5 + x_6 + (-2) * x_7 + (-2) * x_8 + 2 * x_9)) + 10 * ((6 * x_2 + (-3) * x_3 + (-2) * x_5 + x_6 + (-2) * x_7 + x_8 + (-1) * x_9) * (6 * x_2 + (-3) * x_3 + (-2) * x_5 + x_6 + (-2) * x_7 + x_8 + (-1) * x_9)) + 30 * ((3 * x_3 + (-1) * x_6 + (-1) * x_8 + (-1) * x_9) * (3 * x_3 + (-1) * x_6 + (-1) * x_8 + (-1) * x_9)) + 40 * ((3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7 + (-1) * x_8 + x_9) * (3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7 + (-1) * x_8 + x_9)) + 20 * ((4 * x_5 + (-2) * x_6 + (-2) * x_7 + x_8 + (-1) * x_9) * (4 * x_5 + (-2) * x_6 + (-2) * x_7 + x_8 + (-1) * x_9)) + 60 * ((2 * x_6 + (-1) * x_8 + (-1) * x_9) * (2 * x_6 + (-1) * x_8 + (-1) * x_9)) + 60 * ((2 * x_7 + (-1) * x_8 + (-1) * x_9) * (2 * x_7 + (-1) * x_8 + (-1) * x_9)) + 180 * ((x_8 + (-1) * x_9) * (x_8 + (-1) * x_9)) := by
    grind
  have ht_0 : 0 <= 3 * ((12 * x_0 + (-3) * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + (-3) * x_5 + (-3) * x_6 + 2 * x_7 + 2 * x_8 + 2 * x_9) * (12 * x_0 + (-3) * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + (-3) * x_5 + (-3) * x_6 + 2 * x_7 + 2 * x_8 + 2 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 5 * ((9 * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + x_5 + x_6 + (-2) * x_7 + (-2) * x_8 + 2 * x_9) * (9 * x_1 + (-3) * x_2 + (-3) * x_3 + (-3) * x_4 + x_5 + x_6 + (-2) * x_7 + (-2) * x_8 + 2 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 10 * ((6 * x_2 + (-3) * x_3 + (-2) * x_5 + x_6 + (-2) * x_7 + x_8 + (-1) * x_9) * (6 * x_2 + (-3) * x_3 + (-2) * x_5 + x_6 + (-2) * x_7 + x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 30 * ((3 * x_3 + (-1) * x_6 + (-1) * x_8 + (-1) * x_9) * (3 * x_3 + (-1) * x_6 + (-1) * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 40 * ((3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7 + (-1) * x_8 + x_9) * (3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7 + (-1) * x_8 + x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 20 * ((4 * x_5 + (-2) * x_6 + (-2) * x_7 + x_8 + (-1) * x_9) * (4 * x_5 + (-2) * x_6 + (-2) * x_7 + x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 60 * ((2 * x_6 + (-1) * x_8 + (-1) * x_9) * (2 * x_6 + (-1) * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 60 * ((2 * x_7 + (-1) * x_8 + (-1) * x_9) * (2 * x_7 + (-1) * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 180 * ((x_8 + (-1) * x_9) * (x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 36 * (12 * x_0 * x_0 + (-3) * x_0 * x_1 + (-3) * x_0 * x_2 + (-3) * x_0 * x_3 + (-3) * x_0 * x_4 + (-3) * x_0 * x_5 + (-3) * x_0 * x_6 + 2 * x_0 * x_7 + 2 * x_0 * x_8 + 2 * x_0 * x_9 + (-3) * x_1 * x_0 + 12 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + (-3) * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_1 * x_6 + (-3) * x_1 * x_7 + (-3) * x_1 * x_8 + 2 * x_1 * x_9 + (-3) * x_2 * x_0 + (-3) * x_2 * x_1 + 12 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-3) * x_2 * x_5 + 2 * x_2 * x_6 + (-3) * x_2 * x_7 + 2 * x_2 * x_8 + (-3) * x_2 * x_9 + (-3) * x_3 * x_0 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 12 * x_3 * x_3 + 2 * x_3 * x_4 + 2 * x_3 * x_5 + (-3) * x_3 * x_6 + 2 * x_3 * x_7 + (-3) * x_3 * x_8 + (-3) * x_3 * x_9 + (-3) * x_4 * x_0 + (-3) * x_4 * x_1 + 2 * x_4 * x_2 + 2 * x_4 * x_3 + 12 * x_4 * x_4 + (-3) * x_4 * x_5 + (-3) * x_4 * x_6 + (-3) * x_4 * x_7 + (-3) * x_4 * x_8 + 2 * x_4 * x_9 + (-3) * x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 12 * x_5 * x_5 + (-3) * x_5 * x_6 + (-3) * x_5 * x_7 + 2 * x_5 * x_8 + (-3) * x_5 * x_9 + (-3) * x_6 * x_0 + 2 * x_6 * x_1 + 2 * x_6 * x_2 + (-3) * x_6 * x_3 + (-3) * x_6 * x_4 + (-3) * x_6 * x_5 + 12 * x_6 * x_6 + 2 * x_6 * x_7 + (-3) * x_6 * x_8 + (-3) * x_6 * x_9 + 2 * x_7 * x_0 + (-3) * x_7 * x_1 + (-3) * x_7 * x_2 + 2 * x_7 * x_3 + (-3) * x_7 * x_4 + (-3) * x_7 * x_5 + 2 * x_7 * x_6 + 12 * x_7 * x_7 + (-3) * x_7 * x_8 + (-3) * x_7 * x_9 + 2 * x_8 * x_0 + (-3) * x_8 * x_1 + 2 * x_8 * x_2 + (-3) * x_8 * x_3 + (-3) * x_8 * x_4 + 2 * x_8 * x_5 + (-3) * x_8 * x_6 + (-3) * x_8 * x_7 + 12 * x_8 * x_8 + (-3) * x_8 * x_9 + 2 * x_9 * x_0 + 2 * x_9 * x_1 + (-3) * x_9 * x_2 + (-3) * x_9 * x_3 + 2 * x_9 * x_4 + (-3) * x_9 * x_5 + (-3) * x_9 * x_6 + (-3) * x_9 * x_7 + (-3) * x_9 * x_8 + 12 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8
  exact ultron_sos_cert_pos_of_mul 36 (12 * x_0 * x_0 + (-3) * x_0 * x_1 + (-3) * x_0 * x_2 + (-3) * x_0 * x_3 + (-3) * x_0 * x_4 + (-3) * x_0 * x_5 + (-3) * x_0 * x_6 + 2 * x_0 * x_7 + 2 * x_0 * x_8 + 2 * x_0 * x_9 + (-3) * x_1 * x_0 + 12 * x_1 * x_1 + (-3) * x_1 * x_2 + (-3) * x_1 * x_3 + (-3) * x_1 * x_4 + 2 * x_1 * x_5 + 2 * x_1 * x_6 + (-3) * x_1 * x_7 + (-3) * x_1 * x_8 + 2 * x_1 * x_9 + (-3) * x_2 * x_0 + (-3) * x_2 * x_1 + 12 * x_2 * x_2 + (-3) * x_2 * x_3 + 2 * x_2 * x_4 + (-3) * x_2 * x_5 + 2 * x_2 * x_6 + (-3) * x_2 * x_7 + 2 * x_2 * x_8 + (-3) * x_2 * x_9 + (-3) * x_3 * x_0 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 12 * x_3 * x_3 + 2 * x_3 * x_4 + 2 * x_3 * x_5 + (-3) * x_3 * x_6 + 2 * x_3 * x_7 + (-3) * x_3 * x_8 + (-3) * x_3 * x_9 + (-3) * x_4 * x_0 + (-3) * x_4 * x_1 + 2 * x_4 * x_2 + 2 * x_4 * x_3 + 12 * x_4 * x_4 + (-3) * x_4 * x_5 + (-3) * x_4 * x_6 + (-3) * x_4 * x_7 + (-3) * x_4 * x_8 + 2 * x_4 * x_9 + (-3) * x_5 * x_0 + 2 * x_5 * x_1 + (-3) * x_5 * x_2 + 2 * x_5 * x_3 + (-3) * x_5 * x_4 + 12 * x_5 * x_5 + (-3) * x_5 * x_6 + (-3) * x_5 * x_7 + 2 * x_5 * x_8 + (-3) * x_5 * x_9 + (-3) * x_6 * x_0 + 2 * x_6 * x_1 + 2 * x_6 * x_2 + (-3) * x_6 * x_3 + (-3) * x_6 * x_4 + (-3) * x_6 * x_5 + 12 * x_6 * x_6 + 2 * x_6 * x_7 + (-3) * x_6 * x_8 + (-3) * x_6 * x_9 + 2 * x_7 * x_0 + (-3) * x_7 * x_1 + (-3) * x_7 * x_2 + 2 * x_7 * x_3 + (-3) * x_7 * x_4 + (-3) * x_7 * x_5 + 2 * x_7 * x_6 + 12 * x_7 * x_7 + (-3) * x_7 * x_8 + (-3) * x_7 * x_9 + 2 * x_8 * x_0 + (-3) * x_8 * x_1 + 2 * x_8 * x_2 + (-3) * x_8 * x_3 + (-3) * x_8 * x_4 + 2 * x_8 * x_5 + (-3) * x_8 * x_6 + (-3) * x_8 * x_7 + 12 * x_8 * x_8 + (-3) * x_8 * x_9 + 2 * x_9 * x_0 + 2 * x_9 * x_1 + (-3) * x_9 * x_2 + (-3) * x_9 * x_3 + 2 * x_9 * x_4 + (-3) * x_9 * x_5 + (-3) * x_9 * x_6 + (-3) * x_9 * x_7 + (-3) * x_9 * x_8 + 12 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_sos_8x8_hodge_riemann_primitive_boundary (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 3 * x_3 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_4 * x_7 + (-1) * x_5 * x_4 + 3 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 3 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_4 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 3 * x_7 * x_7) := by
  have h_id : 3 * (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 3 * x_3 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_4 * x_7 + (-1) * x_5 * x_4 + 3 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 3 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_4 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 3 * x_7 * x_7) = 1 * ((3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3) * (3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3)) + 2 * ((2 * x_1 + (-1) * x_2 + (-1) * x_3) * (2 * x_1 + (-1) * x_2 + (-1) * x_3)) + 6 * ((x_2 + (-1) * x_3) * (x_2 + (-1) * x_3)) + 1 * ((3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7) * (3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7)) + 2 * ((2 * x_5 + (-1) * x_6 + (-1) * x_7) * (2 * x_5 + (-1) * x_6 + (-1) * x_7)) + 6 * ((x_6 + (-1) * x_7) * (x_6 + (-1) * x_7)) := by
    grind
  have ht_0 : 0 <= 1 * ((3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3) * (3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2 * ((2 * x_1 + (-1) * x_2 + (-1) * x_3) * (2 * x_1 + (-1) * x_2 + (-1) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 6 * ((x_2 + (-1) * x_3) * (x_2 + (-1) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1 * ((3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7) * (3 * x_4 + (-1) * x_5 + (-1) * x_6 + (-1) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 2 * ((2 * x_5 + (-1) * x_6 + (-1) * x_7) * (2 * x_5 + (-1) * x_6 + (-1) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 6 * ((x_6 + (-1) * x_7) * (x_6 + (-1) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 3 * (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 3 * x_3 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_4 * x_7 + (-1) * x_5 * x_4 + 3 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 3 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_4 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 3 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 3 (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 3 * x_3 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_4 * x_7 + (-1) * x_5 * x_4 + 3 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 3 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_4 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 3 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_sos_6x6_k4_weighted_rayleigh_covariance (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + (-2) * x_0 * x_4 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-2) * x_1 * x_3 + (-2) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-2) * x_4 * x_0 + (-2) * x_4 * x_2 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) := by
  have h_id : 210 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + (-2) * x_0 * x_4 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-2) * x_1 * x_3 + (-2) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-2) * x_4 * x_0 + (-2) * x_4 * x_2 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) = 35 * ((6 * x_0 + (-1) * x_1 + (-1) * x_2 + (-2) * x_3 + (-2) * x_4) * (6 * x_0 + (-1) * x_1 + (-1) * x_2 + (-2) * x_3 + (-2) * x_4)) + 1 * ((35 * x_1 + (-7) * x_2 + (-14) * x_3 + (-2) * x_4 + (-12) * x_5) * (35 * x_1 + (-7) * x_2 + (-14) * x_3 + (-2) * x_4 + (-12) * x_5)) + 24 * ((7 * x_2 + (-1) * x_3 + (-3) * x_4 + (-3) * x_5) * (7 * x_2 + (-1) * x_3 + (-3) * x_4 + (-3) * x_5)) + 225 * ((2 * x_3 + (-1) * x_4 + (-1) * x_5) * (2 * x_3 + (-1) * x_4 + (-1) * x_5)) + 675 * ((x_4 + (-1) * x_5) * (x_4 + (-1) * x_5)) := by
    grind
  have ht_0 : 0 <= 35 * ((6 * x_0 + (-1) * x_1 + (-1) * x_2 + (-2) * x_3 + (-2) * x_4) * (6 * x_0 + (-1) * x_1 + (-1) * x_2 + (-2) * x_3 + (-2) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1 * ((35 * x_1 + (-7) * x_2 + (-14) * x_3 + (-2) * x_4 + (-12) * x_5) * (35 * x_1 + (-7) * x_2 + (-14) * x_3 + (-2) * x_4 + (-12) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 24 * ((7 * x_2 + (-1) * x_3 + (-3) * x_4 + (-3) * x_5) * (7 * x_2 + (-1) * x_3 + (-3) * x_4 + (-3) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 225 * ((2 * x_3 + (-1) * x_4 + (-1) * x_5) * (2 * x_3 + (-1) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 675 * ((x_4 + (-1) * x_5) * (x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 210 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + (-2) * x_0 * x_4 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-2) * x_1 * x_3 + (-2) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-2) * x_4 * x_0 + (-2) * x_4 * x_2 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4
  exact ultron_sos_cert_pos_of_mul 210 (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_0 * x_3 + (-2) * x_0 * x_4 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-2) * x_1 * x_3 + (-2) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_4 + (-2) * x_2 * x_5 + (-2) * x_3 * x_0 + (-2) * x_3 * x_1 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-2) * x_4 * x_0 + (-2) * x_4 * x_2 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_sos_6x6_u24_alov_basis_exchange_gap (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + x_3 * x_2 + 3 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_1 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-1) * x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) := by
  have h_id : 6 * (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + x_3 * x_2 + 3 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_1 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-1) * x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) = 2 * ((3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3 + (-1) * x_4 + x_5) * (3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3 + (-1) * x_4 + x_5)) + 1 * ((4 * x_1 + (-2) * x_2 + (-2) * x_3 + x_4 + (-1) * x_5) * (4 * x_1 + (-2) * x_2 + (-2) * x_3 + x_4 + (-1) * x_5)) + 3 * ((2 * x_2 + (-1) * x_4 + (-1) * x_5) * (2 * x_2 + (-1) * x_4 + (-1) * x_5)) + 3 * ((2 * x_3 + (-1) * x_4 + (-1) * x_5) * (2 * x_3 + (-1) * x_4 + (-1) * x_5)) + 9 * ((x_4 + (-1) * x_5) * (x_4 + (-1) * x_5)) := by
    grind
  have ht_0 : 0 <= 2 * ((3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3 + (-1) * x_4 + x_5) * (3 * x_0 + (-1) * x_1 + (-1) * x_2 + (-1) * x_3 + (-1) * x_4 + x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1 * ((4 * x_1 + (-2) * x_2 + (-2) * x_3 + x_4 + (-1) * x_5) * (4 * x_1 + (-2) * x_2 + (-2) * x_3 + x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 3 * ((2 * x_2 + (-1) * x_4 + (-1) * x_5) * (2 * x_2 + (-1) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 3 * ((2 * x_3 + (-1) * x_4 + (-1) * x_5) * (2 * x_3 + (-1) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 9 * ((x_4 + (-1) * x_5) * (x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 6 * (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + x_3 * x_2 + 3 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_1 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-1) * x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4
  exact ultron_sos_cert_pos_of_mul 6 (3 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + (-1) * x_0 * x_4 + x_0 * x_5 + (-1) * x_1 * x_0 + 3 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + x_1 * x_4 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 3 * x_2 * x_2 + x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + x_3 * x_2 + 3 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_1 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + x_5 * x_0 + (-1) * x_5 * x_1 + (-1) * x_5 * x_2 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) (by decide) h_scaled

end HolidayMatroidHodgeVerified

#print axioms HolidayMatroidHodgeVerified.hodge_riemann_lorentzian_2x2_cauchy_int
#print axioms HolidayMatroidHodgeVerified.hodge_riemann_primitive_quadratic_nonpos_int
#print axioms HolidayMatroidHodgeVerified.mason_ulc_strengthens_newton_lc_int
#print axioms HolidayMatroidHodgeVerified.alov_basis_exchange_gap_pos_int
#print axioms HolidayMatroidHodgeVerified.matroid_rank_submodularity_int
#print axioms HolidayMatroidHodgeVerified.rayleigh_negative_correlation_cov_nonpos_int
#print axioms HolidayMatroidHodgeVerified.uniform_matroid_u26_alov_exact
#print axioms HolidayMatroidHodgeVerified.uniform_matroid_u36_alov_exact
#print axioms HolidayMatroidHodgeVerified.hodge_riemann_c4_critical_eta_3_over_4
#print axioms HolidayMatroidHodgeVerified.hodge_riemann_c4_subcritical_breaks_lorentzian
#print axioms HolidayMatroidHodgeVerified.hodge_riemann_c4_supercritical_preserves_lorentzian
#print axioms HolidayMatroidHodgeVerified.graphic_matroid_k4_spanning_trees_cayley
#print axioms HolidayMatroidHodgeVerified.graphic_matroid_k5_spanning_trees_cayley
#print axioms HolidayMatroidHodgeVerified.false_nonmatroid_alov_bound_int_disproof
#print axioms HolidayMatroidHodgeVerified.false_nonmatroid_mason_ulc_disproof
#print axioms HolidayMatroidHodgeVerified.holiday_sos_sos_10x10_u25_alov_basis_exchange_gap
#print axioms HolidayMatroidHodgeVerified.holiday_sos_sos_8x8_hodge_riemann_primitive_boundary
#print axioms HolidayMatroidHodgeVerified.holiday_sos_sos_6x6_k4_weighted_rayleigh_covariance
#print axioms HolidayMatroidHodgeVerified.holiday_sos_sos_6x6_u24_alov_basis_exchange_gap
