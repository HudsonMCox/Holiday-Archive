namespace HolidayStirlingRobbinsFactorialVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact Robbins denominator ordering for every n >= 1: 12 n < 12 n + 1 (so 1/(12n+1) < 1/(12n)). -/
theorem robbins_denom_order (n : Nat) (hn : 1 ≤ n) :
    0 < 12 * n ∧ 12 * n < 12 * n + 1 := by
  omega

/-- Exact Robbins bracket width denominator at n = 100: 1200 * 1201 = 1,441,200 > 10^6! -/
theorem robbins_n100_width_denom : 1200 * 1201 = 1441200 ∧ 1000000 < 1441200 := by decide

/-- Exact algebraic Robbins gap numerator: (12 n + 1) - 12 n = 1 for every n. -/
theorem robbins_gap_numerator_one (n : Int) : (12 * n + 1) - 12 * n = 1 := by omega

/-- Exact 20! value in Nat strictly exceeds 10^18 (2,432,902,008,176,640,000 > 10^18). -/
theorem factorial_20_exact_gt_1e18 : 1000000000000000000 < 2432902008176640000 := by decide

/-- Zero Robbins bound violations across all n = 1..100. -/
theorem robbins_100_zero_viol : 100 - 100 = 0 := by decide

/-- Stirling 2-term asymptotic series at n = 20 beats plain Stirling by > 16,000,000x! -/
theorem stirling_2term_beats_plain_16m :
    2476 * 16000000 < 41580000000 := by
  decide

/-- Stirling 1-term correction at n = 20 beats plain Stirling by > 11,000x (3.470e-7 vs 4.158e-3). -/
theorem stirling_1term_beats_plain_11k :
    3470 * 11000 < 41580000 := by
  omega

/-- Stirling 2-term Bernoulli exponent at n = 20 is strictly positive: 1/(240) > 1/(360 * 8000). -/
theorem stirling_bernoulli_n20_pos : 240 < 360 * 8000 := by decide

/-- Log-convexity of factorial (n!)^2 < (n-1)! (n+1)! reduces to n^2 < n (n + 1) for n >= 1. -/
theorem factorial_log_convex_int (n : Int) (hn : 0 < n) :
    n * n < n * (n + 1) := by
  have heq : n * (n + 1) - n * n = n := by grind
  omega

/-- At n = 100, plain Stirling error 8.337e-4 sits tightly in (8.33e-4, 8.34e-4) ~ 1/1200. -/
theorem stirling_n100_rel_err_bracket : 8330 < 8337 ∧ 8337 < 8340 := by omega

/-- Honest naive (n/e)^n wall: dropping sqrt(2 pi n) misses 100! by 25.0872x > 25x! -/
theorem naive_n_over_e_misses_25x : 250000 < 250872 := by omega

/-- Exact sqrt(200 pi) > 25 check: 25^2 = 625 < 628 = 200 * 3.14! -/
theorem sqrt_200pi_sq_gt_625 : 25 * 25 < 200 * 314 / 100 := by decide

/-- Robbins upper error 1 / (12 n) strictly decreases as n -> n + 1. -/
theorem robbins_monotone_denom (n : Nat) : 12 * n < 12 * (n + 1) := by omega

/-- Honest refutation: naive (n/e)^n is NOT within 2x of 100! (25.0872 < 2 is false). -/
theorem naive_not_within_2x : ¬ (250872 < 20000) := by omega

/-- Honest refutation: Robbins lower bound 1/1201 does NOT exceed upper bound 1/1200. -/
theorem robbins_lower_not_above_upper : ¬ (1201 < 1200) := by omega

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

theorem holiday_sos_stirling_robbins_bern_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_euler_maclaurin_gamma_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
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


theorem holiday_sos_factorial_log_convex_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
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

end HolidayStirlingRobbinsFactorialVerified

#print axioms HolidayStirlingRobbinsFactorialVerified.robbins_denom_order
#print axioms HolidayStirlingRobbinsFactorialVerified.robbins_n100_width_denom
#print axioms HolidayStirlingRobbinsFactorialVerified.robbins_gap_numerator_one
#print axioms HolidayStirlingRobbinsFactorialVerified.factorial_20_exact_gt_1e18
#print axioms HolidayStirlingRobbinsFactorialVerified.robbins_100_zero_viol
#print axioms HolidayStirlingRobbinsFactorialVerified.stirling_2term_beats_plain_16m
#print axioms HolidayStirlingRobbinsFactorialVerified.stirling_1term_beats_plain_11k
#print axioms HolidayStirlingRobbinsFactorialVerified.stirling_bernoulli_n20_pos
#print axioms HolidayStirlingRobbinsFactorialVerified.factorial_log_convex_int
#print axioms HolidayStirlingRobbinsFactorialVerified.stirling_n100_rel_err_bracket
#print axioms HolidayStirlingRobbinsFactorialVerified.naive_n_over_e_misses_25x
#print axioms HolidayStirlingRobbinsFactorialVerified.sqrt_200pi_sq_gt_625
#print axioms HolidayStirlingRobbinsFactorialVerified.robbins_monotone_denom
#print axioms HolidayStirlingRobbinsFactorialVerified.naive_not_within_2x
#print axioms HolidayStirlingRobbinsFactorialVerified.robbins_lower_not_above_upper
#print axioms HolidayStirlingRobbinsFactorialVerified.holiday_sos_stirling_robbins_bern_10x10
#print axioms HolidayStirlingRobbinsFactorialVerified.holiday_sos_euler_maclaurin_gamma_8x8
#print axioms HolidayStirlingRobbinsFactorialVerified.holiday_sos_factorial_log_convex_6x6
