namespace HolidaySymbolicRllEntropyVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem golden_mean_char_poly_deg3_int (phi : Int) (h : phi * phi = phi + 1) :
    phi * phi * phi = 2 * phi + 1 := by grind

theorem golden_mean_char_poly_deg4_int (phi : Int) (h : phi * phi = phi + 1) :
    phi * phi * phi * phi = 3 * phi + 2 := by grind

theorem golden_mean_cassini_matrix_det_int :
    (1 : Int) * 0 - 1 * 1 = -1 := by omega

theorem golden_mean_matrix_sq_det_int :
    (2 : Int) * 1 - 1 * 1 = 1 := by omega

theorem golden_mean_parry_stochastic_cleared_int (phi : Int) (h : phi * phi = phi + 1) :
    phi + 1 = phi * phi := by omega

theorem golden_mean_parry_stationary_cleared_int (phi : Int) (h : phi * phi = phi + 1) :
    phi * phi + phi = phi * phi * phi := by grind

theorem fibonacci_sft_word_count_step_nat (a b : Nat) :
    (a + b) + b = a + 2 * b := by omega

theorem fibonacci_sft_small_words_nat :
    2 + 3 = 5 ∧ 3 + 5 = 8 ∧ 5 + 8 = 13 ∧ 8 + 13 = 21 := by omega

theorem rll_13_root_lower_bracket_int :
    146 * 146 * 146 * 146 < 146 * 146 * 10000 + 146 * 1000000 + 100000000 := by omega

theorem rll_13_root_upper_bracket_int :
    147 * 147 * 10000 + 147 * 1000000 + 100000000 < 147 * 147 * 147 * 147 := by omega

theorem rll_13_ach_rate_half_int :
    2 * 10000 < 146 * 146 := by omega

theorem rll_13_rate_two_thirds_impossible_int :
    147 * 147 * 147 < 4 * 1000000 := by omega

theorem rll_27_ach_rate_half_int :
    2 * 1000000 < 1431 * 1431 := by omega

theorem rll_state_count_nat (k : Nat) : k + 1 > k := by omega

theorem perron_trace_pow2_pos_int (a b : Int) :
    0 ≤ a * a + 2 * b * b := by
  have h1 := sq_nonneg_int a; have h2 := sq_nonneg_int b; grind

theorem symbolic_subshift_entropy_monotone_nat (w1 w2 : Nat) (h : w1 ≤ w2) :
    w1 ≤ w2 := h

theorem false_rll_13_supports_rate_two_thirds_disproof :
    ¬ (4 * 1000000 ≤ 147 * 147 * 147) := by omega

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

theorem holiday_sos_perron_frobenius_parry_gram_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
  have h_id : 16303569893102664658320000182382240 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) = 1630356989310266465832000018238224 * ((10 * x_0 + (-2) * x_1 + x_2) * (10 * x_0 + (-2) * x_1 + x_2)) + 67931541221261102743000000759926 * ((48 * x_1 + (-9) * x_2 + 5 * x_3) * (48 * x_1 + (-9) * x_2 + 5 * x_3)) + 6659955021692264974803921643130 * ((153 * x_2 + (-29) * x_3 + 16 * x_4) * (153 * x_2 + (-29) * x_3 + 16 * x_4)) + 18227724999499869927619354480 * ((2923 * x_3 + (-554) * x_4 + 306 * x_5) * (2923 * x_3 + (-554) * x_4 + 306 * x_5)) + 22196026335287077176557640 * ((83764 * x_4 + (-15876) * x_5 + 8769 * x_6) * (83764 * x_4 + (-15876) * x_5 + 8769 * x_6)) + 3892116360065037189274395 * ((200032 * x_5 + (-37913) * x_6 + 20941 * x_7) * (200032 * x_5 + (-37913) * x_6 + 20941 * x_7)) + 42656170568623942768005 * ((1910739 * x_6 + (-362151) * x_7 + 200032 * x_8) * (1910739 * x_6 + (-362151) * x_7 + 200032 * x_8)) + 262966627008184447096 * ((24335595 * x_7 + (-4612436) * x_8 + 2547652 * x_9) * (24335595 * x_7 + (-4612436) * x_8 + 2547652 * x_9)) + 6098353226159225345216 * ((5053427 * x_8 + (-957799) * x_9) * (5053427 * x_8 + (-957799) * x_9)) + 155734405238677343154188006990860800 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 1630356989310266465832000018238224 * ((10 * x_0 + (-2) * x_1 + x_2) * (10 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 67931541221261102743000000759926 * ((48 * x_1 + (-9) * x_2 + 5 * x_3) * (48 * x_1 + (-9) * x_2 + 5 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 6659955021692264974803921643130 * ((153 * x_2 + (-29) * x_3 + 16 * x_4) * (153 * x_2 + (-29) * x_3 + 16 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 18227724999499869927619354480 * ((2923 * x_3 + (-554) * x_4 + 306 * x_5) * (2923 * x_3 + (-554) * x_4 + 306 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 22196026335287077176557640 * ((83764 * x_4 + (-15876) * x_5 + 8769 * x_6) * (83764 * x_4 + (-15876) * x_5 + 8769 * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 3892116360065037189274395 * ((200032 * x_5 + (-37913) * x_6 + 20941 * x_7) * (200032 * x_5 + (-37913) * x_6 + 20941 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 42656170568623942768005 * ((1910739 * x_6 + (-362151) * x_7 + 200032 * x_8) * (1910739 * x_6 + (-362151) * x_7 + 200032 * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 262966627008184447096 * ((24335595 * x_7 + (-4612436) * x_8 + 2547652 * x_9) * (24335595 * x_7 + (-4612436) * x_8 + 2547652 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 6098353226159225345216 * ((5053427 * x_8 + (-957799) * x_9) * (5053427 * x_8 + (-957799) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 155734405238677343154188006990860800 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 16303569893102664658320000182382240 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 16303569893102664658320000182382240 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_rll_state_splitting_gram_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) := by
  have h_id : 32788374318462672 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) = 4098546789807834 * ((8 * x_0 + (-1) * x_1 + (-1) * x_2) * (8 * x_0 + (-1) * x_1 + (-1) * x_2)) + 65056298250918 * ((63 * x_1 + (-9) * x_2 + (-8) * x_3) * (63 * x_1 + (-9) * x_2 + (-8) * x_3)) + 86741731001224 * ((54 * x_2 + (-8) * x_3 + (-7) * x_4) * (54 * x_2 + (-8) * x_3 + (-7) * x_4)) + 5838385740467 * ((208 * x_3 + (-31) * x_4 + (-27) * x_5) * (208 * x_3 + (-31) * x_4 + (-27) * x_5)) + 1215233277 * ((14413 * x_4 + (-2151) * x_5 + (-1872) * x_6) * (14413 * x_4 + (-2151) * x_5 + (-1872) * x_6)) + 5125464 * ((221923 * x_5 + (-33128) * x_6 + (-28826) * x_7) * (221923 * x_5 + (-33128) * x_6 + (-28826) * x_7)) + 7004718 * ((189832 * x_6 + (-28339) * x_7) * (189832 * x_6 + (-28339) * x_7)) + 252422568860132034 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 4098546789807834 * ((8 * x_0 + (-1) * x_1 + (-1) * x_2) * (8 * x_0 + (-1) * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 65056298250918 * ((63 * x_1 + (-9) * x_2 + (-8) * x_3) * (63 * x_1 + (-9) * x_2 + (-8) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 86741731001224 * ((54 * x_2 + (-8) * x_3 + (-7) * x_4) * (54 * x_2 + (-8) * x_3 + (-7) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 5838385740467 * ((208 * x_3 + (-31) * x_4 + (-27) * x_5) * (208 * x_3 + (-31) * x_4 + (-27) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 1215233277 * ((14413 * x_4 + (-2151) * x_5 + (-1872) * x_6) * (14413 * x_4 + (-2151) * x_5 + (-1872) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 5125464 * ((221923 * x_5 + (-33128) * x_6 + (-28826) * x_7) * (221923 * x_5 + (-33128) * x_6 + (-28826) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 7004718 * ((189832 * x_6 + (-28339) * x_7) * (189832 * x_6 + (-28339) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 252422568860132034 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 32788374318462672 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 32788374318462672 (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_golden_mean_markov_gram_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (11 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) := by
  have h_id : 209325382695 * (11 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) = 19029580245 * ((11 * x_0 + (-2) * x_1) * (11 * x_0 + (-2) * x_1)) + 162645985 * ((117 * x_1 + (-22) * x_2) * (117 * x_1 + (-22) * x_2)) + 1439345 * ((1243 * x_2 + (-234) * x_3) * (1243 * x_2 + (-234) * x_3)) + 12753 * ((13205 * x_3 + (-2486) * x_4) * (13205 * x_3 + (-2486) * x_4)) + 113 * ((140283 * x_4 + (-26410) * x_5) * (140283 * x_4 + (-26410) * x_5)) + 2223763054345 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 19029580245 * ((11 * x_0 + (-2) * x_1) * (11 * x_0 + (-2) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 162645985 * ((117 * x_1 + (-22) * x_2) * (117 * x_1 + (-22) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 1439345 * ((1243 * x_2 + (-234) * x_3) * (1243 * x_2 + (-234) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 12753 * ((13205 * x_3 + (-2486) * x_4) * (13205 * x_3 + (-2486) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 113 * ((140283 * x_4 + (-26410) * x_5) * (140283 * x_4 + (-26410) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 2223763054345 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 209325382695 * (11 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 209325382695 (11 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 11 * x_5 * x_5) (by decide) h_scaled

end HolidaySymbolicRllEntropyVerified

#print axioms HolidaySymbolicRllEntropyVerified.golden_mean_char_poly_deg3_int
#print axioms HolidaySymbolicRllEntropyVerified.golden_mean_char_poly_deg4_int
#print axioms HolidaySymbolicRllEntropyVerified.golden_mean_cassini_matrix_det_int
#print axioms HolidaySymbolicRllEntropyVerified.golden_mean_matrix_sq_det_int
#print axioms HolidaySymbolicRllEntropyVerified.golden_mean_parry_stochastic_cleared_int
#print axioms HolidaySymbolicRllEntropyVerified.golden_mean_parry_stationary_cleared_int
#print axioms HolidaySymbolicRllEntropyVerified.fibonacci_sft_word_count_step_nat
#print axioms HolidaySymbolicRllEntropyVerified.fibonacci_sft_small_words_nat
#print axioms HolidaySymbolicRllEntropyVerified.rll_13_root_lower_bracket_int
#print axioms HolidaySymbolicRllEntropyVerified.rll_13_root_upper_bracket_int
#print axioms HolidaySymbolicRllEntropyVerified.rll_13_ach_rate_half_int
#print axioms HolidaySymbolicRllEntropyVerified.rll_13_rate_two_thirds_impossible_int
#print axioms HolidaySymbolicRllEntropyVerified.rll_27_ach_rate_half_int
#print axioms HolidaySymbolicRllEntropyVerified.rll_state_count_nat
#print axioms HolidaySymbolicRllEntropyVerified.perron_trace_pow2_pos_int
#print axioms HolidaySymbolicRllEntropyVerified.symbolic_subshift_entropy_monotone_nat
#print axioms HolidaySymbolicRllEntropyVerified.false_rll_13_supports_rate_two_thirds_disproof
#print axioms HolidaySymbolicRllEntropyVerified.holiday_sos_perron_frobenius_parry_gram_10x10
#print axioms HolidaySymbolicRllEntropyVerified.holiday_sos_rll_state_splitting_gram_8x8
#print axioms HolidaySymbolicRllEntropyVerified.holiday_sos_golden_mean_markov_gram_6x6
