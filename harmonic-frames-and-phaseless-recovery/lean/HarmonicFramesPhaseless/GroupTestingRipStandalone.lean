namespace HolidayGroupTestingRipVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem kautz_singleton_disjunct_margin_nat (q k d : Nat) (h : d * (k - 1) < q) :
    1 ≤ q - d * (k - 1) := by omega

theorem kautz_singleton_f7_exact_params_nat :
    7 * 7 = 49 ∧ 7 * 7 * 7 = 343 ∧ 3 * (3 - 1) < 7 := by omega

theorem kautz_singleton_f11_exact_params_nat :
    11 * 11 = 121 ∧ 11 * 11 * 11 = 1331 ∧ 5 * (3 - 1) < 11 := by omega

theorem kautz_singleton_over_capacity_f7_wall_nat :
    ¬ (7 * (3 - 1) < 7) := by omega

theorem kautz_singleton_overlap_bound_int (q d k : Int) (h : d * (k - 1) < q) :
    0 < q - d * (k - 1) := by omega

theorem gershgorin_rip_margin_int (mu_num mu_den k : Int) (_hd : 0 < mu_den)
    (h : (k - 1) * mu_num < mu_den) :
    0 < mu_den - (k - 1) * mu_num := by omega

theorem omp_exact_recovery_margin_int (mu_num mu_den k : Int)
    (h : (2 * k - 1) * mu_num < mu_den) :
    k * mu_num < mu_den - (k - 1) * mu_num := by grind

theorem rip_isometry_sandwich_width_int (delta x : Int) :
    (1 + delta) * (x * x) - (1 - delta) * (x * x) = 2 * delta * (x * x) := by grind

theorem rip_isometry_midpoint_int (delta x : Int) :
    (1 + delta) * (x * x) + (1 - delta) * (x * x) = 2 * (x * x) := by grind

theorem welch_numerator_pos_int (m n : Int) (h : m < n) :
    0 < n - m := by omega

theorem welch_denominator_pos_int (m n : Int) (hm : 0 < m) (hn : 1 < n) :
    0 < m * (n - 1) := Int.mul_pos hm (by omega)

theorem comp_zero_false_negative_int (a b : Int) (h : a ≤ b) :
    0 ≤ b - a := by omega

theorem reed_solomon_distinct_roots_bound_nat (q k : Nat) (hk : 1 ≤ k) (hq : k ≤ q) :
    k - 1 < q := by omega

theorem kautz_singleton_compression_ratio_int (q : Int) :
    q * q * q = q * (q * q) := by grind

theorem rip_coherence_gram_diag_dominance_int (d off : Int) (h : off < d) :
    0 < d - off := by omega

theorem group_testing_pool_count_square_int (q : Int) :
    0 ≤ q * q := sq_nonneg_int q

theorem false_over_capacity_disjunct_int_disproof :
    ¬ (∀ d : Int, 2 * d < 7) := by
  intro h; have h1 := h 7; omega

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

theorem holiday_sos_kautz_singleton_rip_gram_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 10 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_6 * x_8 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 10 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_7 * x_9 + (-1) * x_8 * x_6 + (-1) * x_8 * x_7 + 10 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_7 + (-1) * x_9 * x_8 + 10 * x_9 * x_9) := by
  have h_id : 2769831865167855784535615135760 * (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 10 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_6 * x_8 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 10 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_7 * x_9 + (-1) * x_8 * x_6 + (-1) * x_8 * x_7 + 10 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_7 + (-1) * x_9 * x_8 + 10 * x_9 * x_9) = 276983186516785578453561513576 * ((10 * x_0 + (-1) * x_1 + (-1) * x_2) * (10 * x_0 + (-1) * x_1 + (-1) * x_2)) + 2797809964816015943975368824 * ((99 * x_1 + (-11) * x_2 + (-10) * x_3) * (99 * x_1 + (-11) * x_2 + (-10) * x_3)) + 3497262456020019929969211030 * ((88 * x_2 + (-10) * x_3 + (-9) * x_4) * (88 * x_2 + (-10) * x_3 + (-9) * x_4)) + 146397033042698508696385578 * ((430 * x_3 + (-49) * x_4 + (-44) * x_5) * (430 * x_3 + (-49) * x_4 + (-44) * x_5)) + 12670679681729142175557 * ((46216 * x_4 + (-5269) * x_5 + (-4730) * x_6) * (46216 * x_4 + (-5269) * x_5 + (-4730) * x_6)) + 33180593836376021035 * ((903123 * x_5 + (-102970) * x_6 + (-92432) * x_7) * (903123 * x_5 + (-102970) * x_6 + (-92432) * x_7)) + 347565431617754168 * ((8824090 * x_6 + (-1006093) * x_7 + (-903123) * x_8) * (8824090 * x_6 + (-1006093) * x_7 + (-903123) * x_8)) + 440530576375572072 * ((7837907 * x_7 + (-893653) * x_8 + (-802190) * x_9) * (7837907 * x_7 + (-893653) * x_8 + (-802190) * x_9)) + 2657986960218698880 * ((3190889 * x_8 + (-363815) * x_9) * (3190889 * x_8 + (-363815) * x_9)) + 27063018597262936173930358070400 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 276983186516785578453561513576 * ((10 * x_0 + (-1) * x_1 + (-1) * x_2) * (10 * x_0 + (-1) * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2797809964816015943975368824 * ((99 * x_1 + (-11) * x_2 + (-10) * x_3) * (99 * x_1 + (-11) * x_2 + (-10) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 3497262456020019929969211030 * ((88 * x_2 + (-10) * x_3 + (-9) * x_4) * (88 * x_2 + (-10) * x_3 + (-9) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 146397033042698508696385578 * ((430 * x_3 + (-49) * x_4 + (-44) * x_5) * (430 * x_3 + (-49) * x_4 + (-44) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 12670679681729142175557 * ((46216 * x_4 + (-5269) * x_5 + (-4730) * x_6) * (46216 * x_4 + (-5269) * x_5 + (-4730) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 33180593836376021035 * ((903123 * x_5 + (-102970) * x_6 + (-92432) * x_7) * (903123 * x_5 + (-102970) * x_6 + (-92432) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 347565431617754168 * ((8824090 * x_6 + (-1006093) * x_7 + (-903123) * x_8) * (8824090 * x_6 + (-1006093) * x_7 + (-903123) * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 440530576375572072 * ((7837907 * x_7 + (-893653) * x_8 + (-802190) * x_9) * (7837907 * x_7 + (-893653) * x_8 + (-802190) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 2657986960218698880 * ((3190889 * x_8 + (-363815) * x_9) * (3190889 * x_8 + (-363815) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 27063018597262936173930358070400 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 2769831865167855784535615135760 * (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 10 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_6 * x_8 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 10 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_7 * x_9 + (-1) * x_8 * x_6 + (-1) * x_8 * x_7 + 10 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_7 + (-1) * x_9 * x_8 + 10 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 2769831865167855784535615135760 (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_4 * x_6 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_5 * x_7 + (-1) * x_6 * x_4 + (-1) * x_6 * x_5 + 10 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_6 * x_8 + (-1) * x_7 * x_5 + (-1) * x_7 * x_6 + 10 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_7 * x_9 + (-1) * x_8 * x_6 + (-1) * x_8 * x_7 + 10 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_7 + (-1) * x_9 * x_8 + 10 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_gershgorin_coherence_gram_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) := by
  have h_id : 20186722292022000 * (9 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) = 2242969143558000 * ((9 * x_0 + (-1) * x_1 + x_2) * (9 * x_0 + (-1) * x_1 + x_2)) + 28037114294475 * ((80 * x_1 + (-8) * x_2 + 9 * x_3) * (80 * x_1 + (-8) * x_2 + 9 * x_3)) + 22939457150025 * ((88 * x_2 + (-9) * x_3 + 10 * x_4) * (88 * x_2 + (-9) * x_3 + 10 * x_4)) + 296375415375 * ((774 * x_3 + (-79) * x_4 + 88 * x_5) * (774 * x_3 + (-79) * x_4 + 88 * x_5)) + 59866125 * ((54457 * x_4 + (-5560) * x_5 + 6192 * x_6) * (54457 * x_4 + (-5560) * x_5 + 6192 * x_6)) + 774000 * ((478929 * x_5 + (-48897) * x_6 + 54457 * x_7) * (478929 * x_5 + (-48897) * x_6 + 54457 * x_7)) + 23056256 * ((87750 * x_6 + (-8959) * x_7) * (87750 * x_6 + (-8959) * x_7)) + 177534573458433664 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 2242969143558000 * ((9 * x_0 + (-1) * x_1 + x_2) * (9 * x_0 + (-1) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 28037114294475 * ((80 * x_1 + (-8) * x_2 + 9 * x_3) * (80 * x_1 + (-8) * x_2 + 9 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 22939457150025 * ((88 * x_2 + (-9) * x_3 + 10 * x_4) * (88 * x_2 + (-9) * x_3 + 10 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 296375415375 * ((774 * x_3 + (-79) * x_4 + 88 * x_5) * (774 * x_3 + (-79) * x_4 + 88 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 59866125 * ((54457 * x_4 + (-5560) * x_5 + 6192 * x_6) * (54457 * x_4 + (-5560) * x_5 + 6192 * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 774000 * ((478929 * x_5 + (-48897) * x_6 + 54457 * x_7) * (478929 * x_5 + (-48897) * x_6 + 54457 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 23056256 * ((87750 * x_6 + (-8959) * x_7) * (87750 * x_6 + (-8959) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 177534573458433664 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 20186722292022000 * (9 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 20186722292022000 (9 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 9 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 9 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_comp_disjunct_support_gram_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) := by
  have h_id : 16728360 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) = 6691344 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) + 278806 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) + 12122 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) + 528 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) + 23 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) + 160300777 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 6691344 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 278806 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 12122 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 528 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 23 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 160300777 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 16728360 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 16728360 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5) (by decide) h_scaled

end HolidayGroupTestingRipVerified

#print axioms HolidayGroupTestingRipVerified.kautz_singleton_disjunct_margin_nat
#print axioms HolidayGroupTestingRipVerified.kautz_singleton_f7_exact_params_nat
#print axioms HolidayGroupTestingRipVerified.kautz_singleton_f11_exact_params_nat
#print axioms HolidayGroupTestingRipVerified.kautz_singleton_over_capacity_f7_wall_nat
#print axioms HolidayGroupTestingRipVerified.kautz_singleton_overlap_bound_int
#print axioms HolidayGroupTestingRipVerified.gershgorin_rip_margin_int
#print axioms HolidayGroupTestingRipVerified.omp_exact_recovery_margin_int
#print axioms HolidayGroupTestingRipVerified.rip_isometry_sandwich_width_int
#print axioms HolidayGroupTestingRipVerified.rip_isometry_midpoint_int
#print axioms HolidayGroupTestingRipVerified.welch_numerator_pos_int
#print axioms HolidayGroupTestingRipVerified.welch_denominator_pos_int
#print axioms HolidayGroupTestingRipVerified.comp_zero_false_negative_int
#print axioms HolidayGroupTestingRipVerified.reed_solomon_distinct_roots_bound_nat
#print axioms HolidayGroupTestingRipVerified.kautz_singleton_compression_ratio_int
#print axioms HolidayGroupTestingRipVerified.rip_coherence_gram_diag_dominance_int
#print axioms HolidayGroupTestingRipVerified.group_testing_pool_count_square_int
#print axioms HolidayGroupTestingRipVerified.false_over_capacity_disjunct_int_disproof
#print axioms HolidayGroupTestingRipVerified.holiday_sos_kautz_singleton_rip_gram_10x10
#print axioms HolidayGroupTestingRipVerified.holiday_sos_gershgorin_coherence_gram_8x8
#print axioms HolidayGroupTestingRipVerified.holiday_sos_comp_disjunct_support_gram_6x6
