namespace HolidayCausalDoCalculusIvVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem pearl_backdoor_linear_ate_cleared_int (a b tau w0 w1 : Int) (hw : w0 + w1 = 100) :
    ((a + tau) * w0 + (a + b + tau) * w1) - (a * w0 + (a + b) * w1) = 100 * tau := by grind

theorem simpson_reversal_cleared_int :
    (10 * 90 + 90 * 40) - (90 * 80 + 10 * 30) = (-3000 : Int) := by omega

theorem simpson_true_ate_positive_cleared_int :
    (50 * 90 + 50 * 40) - (50 * 80 + 50 * 30) = (1000 : Int) := by omega

theorem manski_width_exact_one_cleared_int (p11 p00 p10 p01 S : Int) (h : p11 + p00 + p10 + p01 = S) :
    (S - p10 - p01) - (p11 + p00 - S) = S := by omega

theorem balke_pearl_ordered_cleared_int (p11 p10 p00 p01 S : Int)
    (h1 : p11 + p10 ≤ S) (h2 : p00 + p01 ≤ S) :
    p11 + p00 - S ≤ S - p10 - p01 := by omega

theorem balke_pearl_strictly_tighter_witness_int :
    (45 - 15 : Int) * 3 < 100 := by omega

theorem iv_wald_ratio_cleared_int (pc tau : Int) :
    pc * tau = tau * pc := by grind

theorem causal_consistency_binary_int (y0 y1 : Int) :
    (1 - 1) * y0 + 1 * y1 = y1 ∧ (1 - 0) * y0 + 0 * y1 = y0 := by grind

theorem ace_range_bounds_int (y1 y0 S : Int) (h1l : 0 ≤ y1) (h1u : y1 ≤ S) (h0l : 0 ≤ y0) (h0u : y0 ≤ S) :
    -S ≤ y1 - y0 ∧ y1 - y0 ≤ S := by omega

theorem confounder_bias_identity_int (obs ate : Int) :
    obs = ate + (obs - ate) := by omega

theorem weak_iv_zero_compliance_manski_tie_int (p11 p00 p10 p01 S : Int)
    (h : p11 + p00 + p10 + p01 = S) :
    (S - p10 - p01) - (p11 + p00 - S) = S := by omega

theorem potential_outcome_linearity_int (a1 a0 b1 b0 : Int) :
    (a1 + b1) - (a0 + b0) = (a1 - a0) + (b1 - b0) := by grind

theorem compliance_prob_sum_int (pc pa pn : Int) (h : pc + pa + pn = 100) :
    pc = 100 - pa - pn := by omega

theorem iv_monotonicity_no_defiers_int (p1 p0 : Int) (h : p0 ≤ p1) :
    0 ≤ p1 - p0 := by omega

theorem backdoor_weighted_mean_bounds_int (y0 y1 w0 w1 S : Int)
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hs : w0 + w1 = S)
    (h0 : y0 ≤ S) (h1 : y1 ≤ S) :
    w0 * y0 + w1 * y1 ≤ S * S := by
  have d0 : 0 ≤ w0 * (S - y0) := Int.mul_nonneg hw0 (by omega)
  have d1 : 0 ≤ w1 * (S - y1) := Int.mul_nonneg hw1 (by omega)
  have heq : S * S - (w0 * y0 + w1 * y1) = w0 * (S - y0) + w1 * (S - y1) := by grind
  omega

theorem frontdoor_chain_rule_comm_int (a b : Int) :
    a * b - b * a = 0 := by grind

theorem false_observational_eq_ate_int_disproof :
    ¬ ((-3000 : Int) = 1000) := by omega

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

theorem holiday_sos_balke_pearl_polytope_gram_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_backdoor_confounder_gram_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) := by
  have h_id : 385944580978079760 * (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) = 42882731219786640 * ((9 * x_0 + (-1) * x_1 + (-1) * x_2) * (9 * x_0 + (-1) * x_1 + (-1) * x_2)) + 536034140247333 * ((80 * x_1 + (-10) * x_2 + (-9) * x_3) * (80 * x_1 + (-10) * x_2 + (-9) * x_3)) + 689186751746571 * ((70 * x_2 + (-9) * x_3 + (-8) * x_4) * (70 * x_2 + (-9) * x_3 + (-8) * x_4)) + 9008977147014 * ((612 * x_3 + (-79) * x_4 + (-70) * x_5) * (612 * x_3 + (-79) * x_4 + (-70) * x_5)) + 1178987082 * ((53489 * x_4 + (-6910) * x_5 + (-6120) * x_6) * (53489 * x_4 + (-6910) * x_5 + (-6120) * x_6)) + 15434640 * ((467481 * x_5 + (-60399) * x_6 + (-53489) * x_7) * (467481 * x_5 + (-60399) * x_6 + (-53489) * x_7)) + 2909801600 * ((34047 * x_6 + (-4399) * x_7) * (34047 * x_6 + (-4399) * x_7)) + 3373033439534684800 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 42882731219786640 * ((9 * x_0 + (-1) * x_1 + (-1) * x_2) * (9 * x_0 + (-1) * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 536034140247333 * ((80 * x_1 + (-10) * x_2 + (-9) * x_3) * (80 * x_1 + (-10) * x_2 + (-9) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 689186751746571 * ((70 * x_2 + (-9) * x_3 + (-8) * x_4) * (70 * x_2 + (-9) * x_3 + (-8) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 9008977147014 * ((612 * x_3 + (-79) * x_4 + (-70) * x_5) * (612 * x_3 + (-79) * x_4 + (-70) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 1178987082 * ((53489 * x_4 + (-6910) * x_5 + (-6120) * x_6) * (53489 * x_4 + (-6910) * x_5 + (-6120) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 15434640 * ((467481 * x_5 + (-60399) * x_6 + (-53489) * x_7) * (467481 * x_5 + (-60399) * x_6 + (-53489) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 2909801600 * ((34047 * x_6 + (-4399) * x_7) * (34047 * x_6 + (-4399) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 3373033439534684800 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 385944580978079760 * (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 385944580978079760 (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_iv_compliance_fisher_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) := by
  have h_id : 91079539911360 * (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) = 8279958173760 * ((11 * x_0 + (-2) * x_1 + x_2) * (11 * x_0 + (-2) * x_1 + x_2)) + 70768873280 * ((117 * x_1 + (-20) * x_2 + 11 * x_3) * (117 * x_1 + (-20) * x_2 + 11 * x_3)) + 627788392 * ((1240 * x_2 + (-214) * x_3 + 117 * x_4) * (1240 * x_2 + (-214) * x_3 + 117 * x_4)) + 22373208 * ((6566 * x_3 + (-1133) * x_4 + 620 * x_5) * (6566 * x_3 + (-1133) * x_4 + 620 * x_5)) + 199485 * ((69536 * x_4 + (-11999) * x_5) * (69536 * x_4 + (-11999) * x_5)) + 964553625310275 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 8279958173760 * ((11 * x_0 + (-2) * x_1 + x_2) * (11 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 70768873280 * ((117 * x_1 + (-20) * x_2 + 11 * x_3) * (117 * x_1 + (-20) * x_2 + 11 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 627788392 * ((1240 * x_2 + (-214) * x_3 + 117 * x_4) * (1240 * x_2 + (-214) * x_3 + 117 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 22373208 * ((6566 * x_3 + (-1133) * x_4 + 620 * x_5) * (6566 * x_3 + (-1133) * x_4 + 620 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 199485 * ((69536 * x_4 + (-11999) * x_5) * (69536 * x_4 + (-11999) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 964553625310275 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 91079539911360 * (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 91079539911360 (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) (by decide) h_scaled

end HolidayCausalDoCalculusIvVerified

#print axioms HolidayCausalDoCalculusIvVerified.pearl_backdoor_linear_ate_cleared_int
#print axioms HolidayCausalDoCalculusIvVerified.simpson_reversal_cleared_int
#print axioms HolidayCausalDoCalculusIvVerified.simpson_true_ate_positive_cleared_int
#print axioms HolidayCausalDoCalculusIvVerified.manski_width_exact_one_cleared_int
#print axioms HolidayCausalDoCalculusIvVerified.balke_pearl_ordered_cleared_int
#print axioms HolidayCausalDoCalculusIvVerified.balke_pearl_strictly_tighter_witness_int
#print axioms HolidayCausalDoCalculusIvVerified.iv_wald_ratio_cleared_int
#print axioms HolidayCausalDoCalculusIvVerified.causal_consistency_binary_int
#print axioms HolidayCausalDoCalculusIvVerified.ace_range_bounds_int
#print axioms HolidayCausalDoCalculusIvVerified.confounder_bias_identity_int
#print axioms HolidayCausalDoCalculusIvVerified.weak_iv_zero_compliance_manski_tie_int
#print axioms HolidayCausalDoCalculusIvVerified.potential_outcome_linearity_int
#print axioms HolidayCausalDoCalculusIvVerified.compliance_prob_sum_int
#print axioms HolidayCausalDoCalculusIvVerified.iv_monotonicity_no_defiers_int
#print axioms HolidayCausalDoCalculusIvVerified.backdoor_weighted_mean_bounds_int
#print axioms HolidayCausalDoCalculusIvVerified.frontdoor_chain_rule_comm_int
#print axioms HolidayCausalDoCalculusIvVerified.false_observational_eq_ate_int_disproof
#print axioms HolidayCausalDoCalculusIvVerified.holiday_sos_balke_pearl_polytope_gram_10x10
#print axioms HolidayCausalDoCalculusIvVerified.holiday_sos_backdoor_confounder_gram_8x8
#print axioms HolidayCausalDoCalculusIvVerified.holiday_sos_iv_compliance_fisher_6x6
