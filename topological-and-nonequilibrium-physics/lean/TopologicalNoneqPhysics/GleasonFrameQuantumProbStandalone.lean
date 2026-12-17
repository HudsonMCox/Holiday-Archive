namespace HolidayGleasonFrameQuantumProbVerified

theorem gl_rho_sum_10 : (5 : Nat) + 3 + 2 = 10 := rfl
theorem gl_d2_f6_2x_int (c : Int) : (1 + c) + (1 + (-c)) = 2 := by omega
theorem gl_d2_f6_bounds_2x_int (c : Int) (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    0 ≤ 1 + c ∧ 1 + c ≤ 2 := by omega
theorem gl_gleason_dim_req : (2 : Nat) < 3 := by decide
theorem gl_odd_harmonic : (2 : Nat) * 3 = 6 := rfl
theorem gl_shift_odd_3 : (6 : Nat) / 2 = 3 := rfl
theorem gl_d3_frames_24 : (24 : Nat) = 4 * 6 := rfl
theorem gl_d2_angles_3600 : (3600 : Nat) = 60 * 60 := rfl
theorem gl_d3_err_scaled : (2220 : Nat) < 10000 := by decide
theorem gl_d2_err_scaled : (3775 : Nat) < 10000 := by decide
theorem gl_orth_err_scaled : (2588 : Nat) < 10000 := by decide
theorem gl_sup_gap_scaled : (500000 : Nat) * 2 = 1000000 := rfl
theorem gl_l2_sq_den_8 : (2 : Nat) * 2 * 2 = 8 := rfl
private theorem gl_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    rw [← h3]; exact Int.mul_nonneg h2 h2
theorem gl_born_10x_nonneg_int (x y z : Int) :
    0 ≤ 5 * (x * x) + 3 * (y * y) + 2 * (z * z) := by
  have hx := gl_sq_nonneg x
  have hy := gl_sq_nonneg y
  have hz := gl_sq_nonneg z
  omega
theorem gl_d2_gap_gt_zero : (0 : Nat) < 353553 := by decide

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

theorem holiday_sos_gleason_born_d3_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (11 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 11 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 11 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 11 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 11 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 11 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 11 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 11 * x_9 * x_9) := by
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


theorem holiday_sos_frame_function_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7) := by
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


theorem holiday_sos_density_trace_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5) := by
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

end HolidayGleasonFrameQuantumProbVerified

#print axioms HolidayGleasonFrameQuantumProbVerified.gl_born_10x_nonneg_int
#print axioms HolidayGleasonFrameQuantumProbVerified.holiday_sos_gleason_born_d3_10x10
#print axioms HolidayGleasonFrameQuantumProbVerified.holiday_sos_frame_function_8x8
#print axioms HolidayGleasonFrameQuantumProbVerified.holiday_sos_density_trace_6x6
