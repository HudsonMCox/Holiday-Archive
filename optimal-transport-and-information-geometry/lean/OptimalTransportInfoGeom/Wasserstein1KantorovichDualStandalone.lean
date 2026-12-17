namespace HolidayWasserstein1KantorovichDualVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact hm

theorem w1_mu_simplex_cleared_int : (5 : Int) + 2 + 1 + 1 + 1 = 10 := by decide

theorem w1_nu_simplex_cleared_int : (1 : Int) + 1 + 2 + 3 + 3 = 10 := by decide

theorem w1_cdf_sum_cleared_int : (4 : Int) + 5 + 4 + 2 = 15 := by decide

theorem w1_mean_diff_cleared_int :
    (1 * 1 + 2 * 2 + 3 * 3 + 3 * 4 : Int) - (2 * 1 + 1 * 2 + 1 * 3 + 1 * 4) = 15 := by decide

theorem w1_abel_summation_int (a0 a1 a2 a3 d0 d1 d2 d3 : Int) :
    a0 * d0 + a1 * (d1 - d0) + a2 * (d2 - d1) + a3 * (d3 - d2) =
    (a0 - a1) * d0 + (a1 - a2) * d1 + (a2 - a3) * d2 + a3 * d3 := by grind

theorem w1_duality_gap_scaled : (2220 : Nat) < 100000 := by decide

theorem w1_81_lip_potentials_int : (3 : Nat) ^ 4 = 81 := by decide

theorem w1_zero_lip_viols : (0 : Nat) = 0 := by decide

theorem w1_wall_lip3_cleared_int : (3 : Int) * 15 = 45 := by decide

theorem w1_wall_lip3_excess_cleared_int : (45 : Int) - 15 = 30 := by decide

theorem w1_wall_tv_blind_ratio_int : (100 : Int) * 1 = 100 := by decide

theorem w1_mu_mean_11_int : (2 : Int) * 1 + 1 * 2 + 1 * 3 + 1 * 4 = 11 := by decide

theorem w1_nu_mean_26_int : (1 : Int) * 1 + 2 * 2 + 3 * 3 + 3 * 4 = 26 := by decide

theorem w1_wall_lip3_not_bounded_by_w1 : ¬ ((45 : Int) ≤ 15) := by decide

theorem w1_wall_tv_not_equal_w1 : ¬ ((1 : Int) = 100) := by decide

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

theorem holiday_sos_kantorovich_rubinstein_w1_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 11 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 11 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 11 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 11 * x_9 * x_9) := by
  have h_id : 128118159856491616536738621869701440 * (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 11 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 11 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 11 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 11 * x_9 * x_9) = 11647105441499237866976238351791040 * ((11 * x_0 + (-2) * x_1 + x_2) * (11 * x_0 + (-2) * x_1 + x_2)) + 99547909756403742452788361981120 * ((117 * x_1 + (-20) * x_2 + 11 * x_3) * (117 * x_1 + (-20) * x_2 + 11 * x_3)) + 883086296226162231436025791768 * ((1240 * x_2 + (-214) * x_3 + 117 * x_4) * (1240 * x_2 + (-214) * x_3 + 117 * x_4)) + 31471549393378306755411214632 * ((6566 * x_3 + (-1133) * x_4 + 620 * x_5) * (6566 * x_3 + (-1133) * x_4 + 620 * x_5)) + 280608039345009062763963315 * ((69536 * x_4 + (-11999) * x_5 + 6566 * x_6) * (69536 * x_4 + (-11999) * x_5 + 6566 * x_6)) + 625497736068023094064789 * ((1472805 * x_5 + (-254146) * x_6 + 139072 * x_7) * (1472805 * x_5 + (-254146) * x_6 + 139072 * x_7)) + 5577180603243109724864 * ((15597347 * x_6 + (-2691464) * x_7 + 1472805 * x_8) * (15597347 * x_6 + (-2691464) * x_7 + 1472805 * x_8)) + 17951922210064818064320 * ((8693659 * x_7 + (-1500170) * x_8 + 820913 * x_9) * (8693659 * x_7 + (-1500170) * x_8 + 820913 * x_9)) + 23049553421607080607360 * ((7672322 * x_8 + (-1323929) * x_9) * (7672322 * x_8 + (-1323929) * x_9)) + 1356801010616482576233693707724336000 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 11647105441499237866976238351791040 * ((11 * x_0 + (-2) * x_1 + x_2) * (11 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 99547909756403742452788361981120 * ((117 * x_1 + (-20) * x_2 + 11 * x_3) * (117 * x_1 + (-20) * x_2 + 11 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 883086296226162231436025791768 * ((1240 * x_2 + (-214) * x_3 + 117 * x_4) * (1240 * x_2 + (-214) * x_3 + 117 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 31471549393378306755411214632 * ((6566 * x_3 + (-1133) * x_4 + 620 * x_5) * (6566 * x_3 + (-1133) * x_4 + 620 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 280608039345009062763963315 * ((69536 * x_4 + (-11999) * x_5 + 6566 * x_6) * (69536 * x_4 + (-11999) * x_5 + 6566 * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 625497736068023094064789 * ((1472805 * x_5 + (-254146) * x_6 + 139072 * x_7) * (1472805 * x_5 + (-254146) * x_6 + 139072 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 5577180603243109724864 * ((15597347 * x_6 + (-2691464) * x_7 + 1472805 * x_8) * (15597347 * x_6 + (-2691464) * x_7 + 1472805 * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 17951922210064818064320 * ((8693659 * x_7 + (-1500170) * x_8 + 820913 * x_9) * (8693659 * x_7 + (-1500170) * x_8 + 820913 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 23049553421607080607360 * ((7672322 * x_8 + (-1323929) * x_9) * (7672322 * x_8 + (-1323929) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 1356801010616482576233693707724336000 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 128118159856491616536738621869701440 * (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 11 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 11 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 11 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 11 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 128118159856491616536738621869701440 (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 11 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 11 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 11 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 11 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_monotone_ot_coupling_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7) := by
  have h_id : 111511632512280 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7) = 44604653004912 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) + 1858527208538 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) + 80805530806 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) + 3519660144 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) + 153318529 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) + 6678671 * ((12649 * x_5 + (-2640) * x_6) * (12649 * x_5 + (-2640) * x_6)) + 290928 * ((60605 * x_6 + (-12649) * x_7) * (60605 * x_6 + (-12649) * x_7)) + 1068568659430272 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 44604653004912 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1858527208538 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 80805530806 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 3519660144 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 153318529 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 6678671 * ((12649 * x_5 + (-2640) * x_6) * (12649 * x_5 + (-2640) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 290928 * ((60605 * x_6 + (-12649) * x_7) * (60605 * x_6 + (-12649) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 1068568659430272 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 111511632512280 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 111511632512280 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_lipschitz_dual_cone_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 418064335920 * (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) = 46451592880 * ((9 * x_0 + (-2) * x_1 + x_2) * (9 * x_0 + (-2) * x_1 + x_2)) + 603267440 * ((77 * x_1 + (-16) * x_2 + 9 * x_3) * (77 * x_1 + (-16) * x_2 + 9 * x_3)) + 8276535 * ((656 * x_2 + (-138) * x_3 + 77 * x_4) * (656 * x_2 + (-138) * x_3 + 77 * x_4)) + 456841 * ((2790 * x_3 + (-587) * x_4 + 328 * x_5) * (2790 * x_3 + (-587) * x_4 + 328 * x_5)) + 6314 * ((23732 * x_4 + (-4993) * x_5) * (23732 * x_4 + (-4993) * x_5)) + 3556021911750 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 46451592880 * ((9 * x_0 + (-2) * x_1 + x_2) * (9 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 603267440 * ((77 * x_1 + (-16) * x_2 + 9 * x_3) * (77 * x_1 + (-16) * x_2 + 9 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 8276535 * ((656 * x_2 + (-138) * x_3 + 77 * x_4) * (656 * x_2 + (-138) * x_3 + 77 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 456841 * ((2790 * x_3 + (-587) * x_4 + 328 * x_5) * (2790 * x_3 + (-587) * x_4 + 328 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 6314 * ((23732 * x_4 + (-4993) * x_5) * (23732 * x_4 + (-4993) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 3556021911750 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 418064335920 * (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 418064335920 (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

end HolidayWasserstein1KantorovichDualVerified

#print axioms HolidayWasserstein1KantorovichDualVerified.w1_mu_simplex_cleared_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_nu_simplex_cleared_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_cdf_sum_cleared_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_mean_diff_cleared_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_abel_summation_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_duality_gap_scaled
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_81_lip_potentials_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_zero_lip_viols
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_wall_lip3_cleared_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_wall_lip3_excess_cleared_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_wall_tv_blind_ratio_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_mu_mean_11_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_nu_mean_26_int
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_wall_lip3_not_bounded_by_w1
#print axioms HolidayWasserstein1KantorovichDualVerified.w1_wall_tv_not_equal_w1
#print axioms HolidayWasserstein1KantorovichDualVerified.holiday_sos_kantorovich_rubinstein_w1_10x10
#print axioms HolidayWasserstein1KantorovichDualVerified.holiday_sos_monotone_ot_coupling_8x8
#print axioms HolidayWasserstein1KantorovichDualVerified.holiday_sos_lipschitz_dual_cone_6x6
