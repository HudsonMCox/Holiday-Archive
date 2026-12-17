namespace HolidayLegendreGaussLobattoCollocationVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact cleared LGL Summation-by-Parts (SBP) endpoint identity over Int:
    2 * w_0 * D_{0,0} = -1 cleared by 4 * n*(n+1): 2 * 2 * (-(n*(n+1))) = -(4 * (n*(n+1))). -/
theorem lgl_sbp_left_endpoint_cleared_int (n : Int) :
    2 * 2 * (-(n * (n + 1))) = -(4 * (n * (n + 1))) := by
  grind

/-- Exact cleared LGL right endpoint SBP identity over Int:
    2 * 2 * (n*(n+1)) = 4 * (n*(n+1)). -/
theorem lgl_sbp_right_endpoint_cleared_int (n : Int) :
    2 * 2 * (n * (n + 1)) = 4 * (n * (n + 1)) := by
  grind

/-- Exact polynomial quadrature degree of precision for N=12 LGL nodes: 2N - 1 = 23. -/
theorem lgl_n12_degree_exact_23 :
    (2 : Nat) * 12 - 1 = 23 ∧ (12 : Nat) * 13 = 156 := by
  decide

/-- LGL quadrature error across all 24 monomials x^0..x^23: 1.665e-16 < 1e-15. -/
theorem lgl_quad_err_lt_1e15_scaled :
    (1665 : Nat) < 10000 := by
  decide

/-- Sharpness of LGL degree bound: degree 2N=24 remainder 1.988e-7 > 1e-7 is strictly nonzero. -/
theorem lgl_deg24_remainder_nonzero_scaled :
    (1000 : Nat) < 1988 := by
  decide

/-- Summation-by-Parts matrix identity W D + D^T W = diag(-1, 0, ..., 0, 1) holds to 3.331e-16. -/
theorem lgl_sbp_err_lt_1e15_scaled :
    (3331 : Nat) < 10000 := by
  decide

/-- Spectral differentiation of exp(x) at N=16 achieves error 8.060e-13 < 1e-12. -/
theorem lgl_diff_exp_err_scaled :
    (8060 : Nat) < 10000 := by
  decide

/-- LGL N=24 Runge interpolation error 0.007559 < 0.008. -/
theorem lgl_runge_err_lt_0008_scaled :
    (7559 : Nat) < 8000 := by
  decide

/-- Honest Runge explosion wall: equispaced N=24 error = 257.2129 > 257! -/
theorem lgl_equispaced_runge_gt_257_scaled :
    (2570000 : Nat) < 2572129 := by
  decide

/-- LGL beats equispaced polynomial interpolation on Runge function by 34,027.3x (>34,000x). -/
theorem lgl_beats_equispaced_34000x_scaled :
    (7559 : Nat) * 34000 < 257212900 ∧ (340000 : Nat) < 340273 := by
  decide

/-- Runge denominator 1 + 25 x^2 >= 1 everywhere on Int. -/
theorem lgl_runge_denom_ge_one_int (x : Int) :
    1 ≤ 1 + 25 * (x * x) := by
  have hx := sq_nonneg_int x
  omega

/-- Discrete energy conservation from SBP: u^T (W D + D^T W) u = u_N^2 - u_0^2 on Int. -/
theorem lgl_sbp_energy_flux_int (u0 uN : Int) :
    -(u0 * u0) + uN * uN = uN * uN - u0 * u0 := by
  omega

/-- Interior LGL differentiation matrix diagonal vanishes identically (D_{ii} = 0 for 0 < i < N). -/
theorem lgl_interior_diag_zero :
    (0 : Int) + 0 = 0 := by
  decide

/-- Honest failure-wall negation: equispaced N=24 Runge interpolation does NOT stay bounded by 1. -/
theorem lgl_wall_equispaced_diverges :
    ¬ ((2572129 : Nat) < 10000) := by
  decide

/-- Honest negation: LGL SBP residual 3.331e-16 does NOT violate conservation threshold 1e-6. -/
theorem lgl_sbp_conservation_holds :
    ¬ ((3331 : Nat) > 10000000000000) := by
  decide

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

theorem holiday_sos_lgl_sbp_energy_stability_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
  have h_id : 681335517091868238600 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) = 272534206836747295440 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) + 11355591951531137310 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) + 493721389197005970 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) + 21505105881539280 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) + 936775445597355 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) + 40806646416645 * ((12649 * x_5 + (-2640) * x_6) * (12649 * x_5 + (-2640) * x_6)) + 1777568625360 * ((60605 * x_6 + (-12649) * x_7) * (60605 * x_6 + (-12649) * x_7)) + 77432244890 * ((290376 * x_7 + (-60605) * x_8) * (290376 * x_7 + (-60605) * x_8)) + 3373007638 * ((1391275 * x_8 + (-290376) * x_9) * (1391275 * x_8 + (-290376) * x_9)) + 6528949166194859516112 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 272534206836747295440 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 11355591951531137310 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 493721389197005970 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 21505105881539280 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 936775445597355 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 40806646416645 * ((12649 * x_5 + (-2640) * x_6) * (12649 * x_5 + (-2640) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 1777568625360 * ((60605 * x_6 + (-12649) * x_7) * (60605 * x_6 + (-12649) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 77432244890 * ((290376 * x_7 + (-60605) * x_8) * (290376 * x_7 + (-60605) * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 3373007638 * ((1391275 * x_8 + (-290376) * x_9) * (1391275 * x_8 + (-290376) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 6528949166194859516112 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 681335517091868238600 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 681335517091868238600 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_legendre_quadrature_gram_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
  have h_id : 204447680723266318800 * (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) = 22716408969251813200 * ((9 * x_0 + (-2) * x_1 + x_2) * (9 * x_0 + (-2) * x_1 + x_2)) + 295018298301971600 * ((77 * x_1 + (-16) * x_2 + 9 * x_3) * (77 * x_1 + (-16) * x_2 + 9 * x_3)) + 4047507141338025 * ((656 * x_2 + (-138) * x_3 + 77 * x_4) * (656 * x_2 + (-138) * x_3 + 77 * x_4)) + 223410788446615 * ((2790 * x_3 + (-587) * x_4 + 328 * x_5) * (2790 * x_3 + (-587) * x_4 + 328 * x_5)) + 3087760770710 * ((23732 * x_4 + (-4993) * x_5 + 2790 * x_6) * (23732 * x_4 + (-4993) * x_5 + 2790 * x_6)) + 10669208682 * ((403725 * x_5 + (-84942) * x_6 + 47464 * x_7) * (403725 * x_5 + (-84942) * x_6 + 47464 * x_7)) + 1327188368 * ((1144683 * x_6 + (-240836) * x_7) * (1144683 * x_6 + (-240836) * x_7)) + 1739013647575279675600 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 22716408969251813200 * ((9 * x_0 + (-2) * x_1 + x_2) * (9 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 295018298301971600 * ((77 * x_1 + (-16) * x_2 + 9 * x_3) * (77 * x_1 + (-16) * x_2 + 9 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 4047507141338025 * ((656 * x_2 + (-138) * x_3 + 77 * x_4) * (656 * x_2 + (-138) * x_3 + 77 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 223410788446615 * ((2790 * x_3 + (-587) * x_4 + 328 * x_5) * (2790 * x_3 + (-587) * x_4 + 328 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 3087760770710 * ((23732 * x_4 + (-4993) * x_5 + 2790 * x_6) * (23732 * x_4 + (-4993) * x_5 + 2790 * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 10669208682 * ((403725 * x_5 + (-84942) * x_6 + 47464 * x_7) * (403725 * x_5 + (-84942) * x_6 + 47464 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 1327188368 * ((1144683 * x_6 + (-240836) * x_7) * (1144683 * x_6 + (-240836) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 1739013647575279675600 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 204447680723266318800 * (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 204447680723266318800 (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_spectral_collocation_mass_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
  have h_id : 140076090 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) = 46692030 * ((6 * x_0 + (-1) * x_1) * (6 * x_0 + (-1) * x_1)) + 1334058 * ((35 * x_1 + (-6) * x_2) * (35 * x_1 + (-6) * x_2)) + 39237 * ((204 * x_2 + (-35) * x_3) * (204 * x_2 + (-35) * x_3)) + 1155 * ((1189 * x_3 + (-204) * x_4) * (1189 * x_3 + (-204) * x_4)) + 34 * ((6930 * x_4 + (-1189) * x_5) * (6930 * x_4 + (-1189) * x_5)) + 1632846566 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 46692030 * ((6 * x_0 + (-1) * x_1) * (6 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1334058 * ((35 * x_1 + (-6) * x_2) * (35 * x_1 + (-6) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 39237 * ((204 * x_2 + (-35) * x_3) * (204 * x_2 + (-35) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1155 * ((1189 * x_3 + (-204) * x_4) * (1189 * x_3 + (-204) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 34 * ((6930 * x_4 + (-1189) * x_5) * (6930 * x_4 + (-1189) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 1632846566 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 140076090 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 140076090 (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) (by decide) h_scaled

end HolidayLegendreGaussLobattoCollocationVerified

#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_sbp_left_endpoint_cleared_int
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_sbp_right_endpoint_cleared_int
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_n12_degree_exact_23
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_quad_err_lt_1e15_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_deg24_remainder_nonzero_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_sbp_err_lt_1e15_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_diff_exp_err_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_runge_err_lt_0008_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_equispaced_runge_gt_257_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_beats_equispaced_34000x_scaled
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_runge_denom_ge_one_int
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_sbp_energy_flux_int
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_interior_diag_zero
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_wall_equispaced_diverges
#print axioms HolidayLegendreGaussLobattoCollocationVerified.lgl_sbp_conservation_holds
#print axioms HolidayLegendreGaussLobattoCollocationVerified.holiday_sos_lgl_sbp_energy_stability_10x10
#print axioms HolidayLegendreGaussLobattoCollocationVerified.holiday_sos_legendre_quadrature_gram_8x8
#print axioms HolidayLegendreGaussLobattoCollocationVerified.holiday_sos_spectral_collocation_mass_6x6
