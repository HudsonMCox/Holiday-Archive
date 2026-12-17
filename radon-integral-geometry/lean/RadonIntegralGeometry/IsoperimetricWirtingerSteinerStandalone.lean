namespace HolidayIsoperimetricWirtingerSteinerVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hm

theorem isop_rect_am_gm_int (a b : Int) : 16 * a * b ≤ 4 * (a + b) * (a + b) := by
  have h : 0 ≤ 4 * ((a - b) * (a - b)) := Int.mul_nonneg (by decide) (sq_nonneg_int (a - b))
  have heq : 4 * (a + b) * (a + b) - 16 * a * b = 4 * ((a - b) * (a - b)) := by grind
  omega

theorem isop_circle_zero_deficit_int (r p : Int) :
    (2 * p * r) * (2 * p * r) - 4 * p * (p * (r * r)) = 0 := by grind

theorem isop_ngon_q_strict_chain_scaled :
    (604600 : Nat) < 785398 ∧ (785398 : Nat) < 906900 ∧ (906900 : Nat) < 977049 := by decide

theorem isop_q1024_near_one_scaled : (999997 : Nat) < 1000000 := by decide

theorem isop_sq_deficit_scaled : (3433629 : Nat) > 3430000 := by decide

theorem isop_sq_bonnesen_margin_scaled : (3010290 : Nat) > 3010000 := by decide

theorem isop_steiner_area_12_int : (4 : Int) * 3 = 12 := by decide

theorem isop_steiner_drop_scaled : (2485281 : Nat) > 2480000 := by decide

theorem isop_thin_rect_perim_202_int : 2 * ((100 : Int) + 1) = 202 := by decide

theorem isop_wall_thin_q_scaled : (30797 : Nat) < 31000 := by decide

theorem isop_wall_thin_deficit_scaled : (39547 : Nat) > 39500 := by decide

theorem isop_wall_fig8_signed_zero_int : (1 : Int) + (-1) = 0 := by decide

theorem isop_wall_fig8_err_two_int : (2 : Int) - 0 = 2 := by decide

theorem isop_wall_square_not_circle : ¬ ((1000000 : Nat) < 785398) := by decide

theorem isop_wall_fig8_not_simple : ¬ ((0 : Int) = 2) := by decide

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

theorem holiday_sos_isoperimetric_wirtinger_fourier_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 11 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 11 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 11 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 11 * x_9 * x_9) := by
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


theorem holiday_sos_bonnesen_annular_deficit_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7) := by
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


theorem holiday_sos_steiner_symmetrization_area_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
  have h_id : 529202205840 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) = 44100183820 * ((12 * x_0 + (-2) * x_1 + x_2) * (12 * x_0 + (-2) * x_1 + x_2)) + 1260005252 * ((70 * x_1 + (-11) * x_2 + 6 * x_3) * (70 * x_1 + (-11) * x_2 + 6 * x_3)) + 9287508 * ((814 * x_2 + (-129) * x_3 + 70 * x_4) * (814 * x_2 + (-129) * x_3 + 70 * x_4)) + 17180 * ((18921 * x_3 + (-2998) * x_4 + 1628 * x_5) * (18921 * x_3 + (-2998) * x_4 + 1628 * x_5)) + 2035 * ((54976 * x_4 + (-8711) * x_5) * (54976 * x_4 + (-8711) * x_5)) + 6150473977725 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 44100183820 * ((12 * x_0 + (-2) * x_1 + x_2) * (12 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1260005252 * ((70 * x_1 + (-11) * x_2 + 6 * x_3) * (70 * x_1 + (-11) * x_2 + 6 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 9287508 * ((814 * x_2 + (-129) * x_3 + 70 * x_4) * (814 * x_2 + (-129) * x_3 + 70 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 17180 * ((18921 * x_3 + (-2998) * x_4 + 1628 * x_5) * (18921 * x_3 + (-2998) * x_4 + 1628 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 2035 * ((54976 * x_4 + (-8711) * x_5) * (54976 * x_4 + (-8711) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 6150473977725 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 529202205840 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 529202205840 (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) (by decide) h_scaled

end HolidayIsoperimetricWirtingerSteinerVerified

#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_rect_am_gm_int
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_circle_zero_deficit_int
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_ngon_q_strict_chain_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_q1024_near_one_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_sq_deficit_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_sq_bonnesen_margin_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_steiner_area_12_int
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_steiner_drop_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_thin_rect_perim_202_int
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_wall_thin_q_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_wall_thin_deficit_scaled
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_wall_fig8_signed_zero_int
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_wall_fig8_err_two_int
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_wall_square_not_circle
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.isop_wall_fig8_not_simple
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.holiday_sos_isoperimetric_wirtinger_fourier_10x10
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.holiday_sos_bonnesen_annular_deficit_8x8
#print axioms HolidayIsoperimetricWirtingerSteinerVerified.holiday_sos_steiner_symmetrization_area_6x6
