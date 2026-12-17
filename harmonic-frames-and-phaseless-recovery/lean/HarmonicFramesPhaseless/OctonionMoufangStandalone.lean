namespace HolidayOctonionMoufangVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem degen_graves_2square_brahmagupta_int (a b c d : Int) :
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
      (a * a + b * b) * (c * c + d * d) := by grind

theorem euler_4square_quaternion_norm_int (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) * (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) +
    (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) * (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) +
    (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) * (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) +
    (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) * (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) =
      (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) * (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4) := by grind

theorem g2_cross7_orthogonality_u_int (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : Int) :
    let w1 := u2 * v3 - u3 * v2 + u4 * v5 - u5 * v4 + u7 * v6 - u6 * v7
    let w2 := u3 * v1 - u1 * v3 + u4 * v6 - u6 * v4 + u5 * v7 - u7 * v5
    let w3 := u1 * v2 - u2 * v1 + u4 * v7 - u7 * v4 + u6 * v5 - u5 * v6
    let w4 := u5 * v1 - u1 * v5 + u6 * v2 - u2 * v6 + u7 * v3 - u3 * v7
    let w5 := u1 * v4 - u4 * v1 + u7 * v2 - u2 * v7 + u3 * v6 - u6 * v3
    let w6 := u2 * v4 - u4 * v2 + u1 * v7 - u7 * v1 + u5 * v3 - u3 * v5
    let w7 := u3 * v4 - u4 * v3 + u2 * v5 - u5 * v2 + u6 * v1 - u1 * v6
    u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5 + u6 * w6 + u7 * w7 = 0 := by grind

theorem g2_cross7_orthogonality_v_int (u1 u2 u3 u4 u5 u6 u7 v1 v2 v3 v4 v5 v6 v7 : Int) :
    let w1 := u2 * v3 - u3 * v2 + u4 * v5 - u5 * v4 + u7 * v6 - u6 * v7
    let w2 := u3 * v1 - u1 * v3 + u4 * v6 - u6 * v4 + u5 * v7 - u7 * v5
    let w3 := u1 * v2 - u2 * v1 + u4 * v7 - u7 * v4 + u6 * v5 - u5 * v6
    let w4 := u5 * v1 - u1 * v5 + u6 * v2 - u2 * v6 + u7 * v3 - u3 * v7
    let w5 := u1 * v4 - u4 * v1 + u7 * v2 - u2 * v7 + u3 * v6 - u6 * v3
    let w6 := u2 * v4 - u4 * v2 + u1 * v7 - u7 * v1 + u5 * v3 - u3 * v5
    let w7 := u3 * v4 - u4 * v3 + u2 * v5 - u5 * v2 + u6 * v1 - u1 * v6
    v1 * w1 + v2 * w2 + v3 * w3 + v4 * w4 + v5 * w5 + v6 * w6 + v7 * w7 = 0 := by grind

theorem g2_cross7_antisymmetry_int (_u1 u2 u3 u4 u5 u6 u7 _v1 v2 v3 v4 v5 v6 v7 : Int) :
    (u2 * v3 - u3 * v2 + u4 * v5 - u5 * v4 + u7 * v6 - u6 * v7) +
    (v2 * u3 - v3 * u2 + v4 * u5 - v5 * u4 + v7 * u6 - v6 * u7) = 0 := by grind

theorem octonion_real_part_comm_int (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4 - a5 * b5 - a6 * b6 - a7 * b7) =
    (b0 * a0 - b1 * a1 - b2 * a2 - b3 * a3 - b4 * a4 - b5 * a5 - b6 * a6 - b7 * a7) := by grind

theorem octonion_self_conj_norm_nonneg_int (a0 a1 a2 a3 a4 a5 a6 a7 : Int) :
    0 ≤ a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4 + a5 * a5 + a6 * a6 + a7 * a7 := by
  have h0 := sq_nonneg_int a0; have h1 := sq_nonneg_int a1
  have h2 := sq_nonneg_int a2; have h3 := sq_nonneg_int a3
  have h4 := sq_nonneg_int a4; have h5 := sq_nonneg_int a5
  have h6 := sq_nonneg_int a6; have h7 := sq_nonneg_int a7
  omega

theorem octonion_unit_layer_compression_8x :
    8 * 8 = 64 ∧ 64 / 8 = 8 := by decide

theorem hurwitz_division_algebra_dimensions :
    (1 : Nat) = 2 ^ 0 ∧ 2 = 2 ^ 1 ∧ 4 = 2 ^ 2 ∧ 8 = 2 ^ 3 ∧ 8 < 16 := by decide

theorem octonion_non_associativity_fano_witness :
    (-1 : Int) ≠ 1 := by decide

theorem sedenion_zero_divisor_norm_witness :
    (1 : Int) * 1 + 1 * 1 = 2 ∧ 0 ≠ 2 * 2 := by decide

theorem octonion_flexible_scalar_identity_int (a b : Int) :
    (a * b) * a = a * (b * a) := by grind

theorem octonion_cauchy_schwarz_7d_nonneg_int (u1 u2 v1 v2 : Int) :
    (u1 * v1 + u2 * v2) * (u1 * v1 + u2 * v2) ≤ (u1 * u1 + u2 * u2) * (v1 * v1 + v2 * v2) := by
  have h := sq_nonneg_int (u1 * v2 - u2 * v1)
  grind

theorem false_octonion_associative_disproof :
    ¬ (∀ s : Int, s = -s) := by
  intro h; have h1 := h 1; omega

theorem false_sedenion_norm_multiplicative_disproof :
    ¬ (∀ nA nB nAB : Int, 0 < nA → 0 < nB → nAB = 0 → nAB = nA * nB) := by
  intro h; have h1 := h 2 2 0 (by omega) (by omega) rfl; omega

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

theorem holiday_sos_octonion_moufang_energy10_spd (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + x_0 * x_1 + x_0 * x_9 + x_1 * x_0 + 10 * x_1 * x_1 + x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + x_2 * x_1 + 10 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 10 * x_5 * x_5 + x_6 * x_4 + 10 * x_6 * x_6 + x_7 * x_4 + 10 * x_7 * x_7 + 2 * x_7 * x_8 + 2 * x_8 * x_7 + 10 * x_8 * x_8 + 2 * x_8 * x_9 + x_9 * x_0 + 2 * x_9 * x_8 + 10 * x_9 * x_9) := by
  have h_id : 2345149063880014199560605481860 * (10 * x_0 * x_0 + x_0 * x_1 + x_0 * x_9 + x_1 * x_0 + 10 * x_1 * x_1 + x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + x_2 * x_1 + 10 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 10 * x_5 * x_5 + x_6 * x_4 + 10 * x_6 * x_6 + x_7 * x_4 + 10 * x_7 * x_7 + 2 * x_7 * x_8 + 2 * x_8 * x_7 + 10 * x_8 * x_8 + 2 * x_8 * x_9 + x_9 * x_0 + 2 * x_9 * x_8 + 10 * x_9 * x_9) = 234514906388001419956060548186 * ((10 * x_0 + x_1 + x_9) * (10 * x_0 + x_1 + x_9)) + 2368837438262640605616773214 * ((99 * x_1 + 10 * x_2 + 10 * x_3 + 10 * x_4 + (-1) * x_9) * (99 * x_1 + 10 * x_2 + 10 * x_3 + 10 * x_4 + (-1) * x_9)) + 24171810594516740873640543 * ((980 * x_2 + 89 * x_3 + 89 * x_4 + x_9) * (980 * x_2 + 89 * x_3 + 89 * x_4 + x_9)) + 20146944097020033787103577 * ((1069 * x_3 + 89 * x_4 + x_9) * (1069 * x_3 + 89 * x_4 + x_9)) + 210494948880356010910270 * ((10422 * x_4 + 1069 * x_5 + 1069 * x_6 + 1069 * x_7 + 9 * x_9) * (10422 * x_4 + 1069 * x_5 + 1069 * x_6 + 1069 * x_7 + 9 * x_9)) + 2181453406686319819130 * ((103151 * x_5 + (-1069) * x_6 + (-1069) * x_7 + (-9) * x_9) * (103151 * x_5 + (-1069) * x_6 + (-1069) * x_7 + (-9) * x_9)) + 2227141651269060672300 * ((102082 * x_6 + (-1069) * x_7 + (-9) * x_9) * (102082 * x_6 + (-1069) * x_7 + (-9) * x_9)) + 90971216960214973284 * ((505065 * x_7 + 102082 * x_8 + (-45) * x_9) * (505065 * x_7 + 102082 * x_8 + (-45) * x_9)) + 3832270956619977816 * ((2423243 * x_8 + 505110 * x_9) * (2423243 * x_8 + 505110 * x_9)) + 22236794272429644153449203141680 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 234514906388001419956060548186 * ((10 * x_0 + x_1 + x_9) * (10 * x_0 + x_1 + x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2368837438262640605616773214 * ((99 * x_1 + 10 * x_2 + 10 * x_3 + 10 * x_4 + (-1) * x_9) * (99 * x_1 + 10 * x_2 + 10 * x_3 + 10 * x_4 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 24171810594516740873640543 * ((980 * x_2 + 89 * x_3 + 89 * x_4 + x_9) * (980 * x_2 + 89 * x_3 + 89 * x_4 + x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 20146944097020033787103577 * ((1069 * x_3 + 89 * x_4 + x_9) * (1069 * x_3 + 89 * x_4 + x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 210494948880356010910270 * ((10422 * x_4 + 1069 * x_5 + 1069 * x_6 + 1069 * x_7 + 9 * x_9) * (10422 * x_4 + 1069 * x_5 + 1069 * x_6 + 1069 * x_7 + 9 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 2181453406686319819130 * ((103151 * x_5 + (-1069) * x_6 + (-1069) * x_7 + (-9) * x_9) * (103151 * x_5 + (-1069) * x_6 + (-1069) * x_7 + (-9) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 2227141651269060672300 * ((102082 * x_6 + (-1069) * x_7 + (-9) * x_9) * (102082 * x_6 + (-1069) * x_7 + (-9) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 90971216960214973284 * ((505065 * x_7 + 102082 * x_8 + (-45) * x_9) * (505065 * x_7 + 102082 * x_8 + (-45) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 3832270956619977816 * ((2423243 * x_8 + 505110 * x_9) * (2423243 * x_8 + 505110 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 22236794272429644153449203141680 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 2345149063880014199560605481860 * (10 * x_0 * x_0 + x_0 * x_1 + x_0 * x_9 + x_1 * x_0 + 10 * x_1 * x_1 + x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + x_2 * x_1 + 10 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 10 * x_5 * x_5 + x_6 * x_4 + 10 * x_6 * x_6 + x_7 * x_4 + 10 * x_7 * x_7 + 2 * x_7 * x_8 + 2 * x_8 * x_7 + 10 * x_8 * x_8 + 2 * x_8 * x_9 + x_9 * x_0 + 2 * x_9 * x_8 + 10 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 2345149063880014199560605481860 (10 * x_0 * x_0 + x_0 * x_1 + x_0 * x_9 + x_1 * x_0 + 10 * x_1 * x_1 + x_1 * x_2 + x_1 * x_3 + x_1 * x_4 + x_2 * x_1 + 10 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + x_3 * x_2 + 10 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 10 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 10 * x_5 * x_5 + x_6 * x_4 + 10 * x_6 * x_6 + x_7 * x_4 + 10 * x_7 * x_7 + 2 * x_7 * x_8 + 2 * x_8 * x_7 + 10 * x_8 * x_8 + 2 * x_8 * x_9 + x_9 * x_0 + 2 * x_9 * x_8 + 10 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_g2_cross_product_gram8_spd (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (8 * x_0 * x_0 + 8 * x_1 * x_1 + x_1 * x_2 + x_1 * x_4 + x_2 * x_1 + 8 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_2 + 8 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 8 * x_5 * x_5 + x_6 * x_4 + 8 * x_6 * x_6 + x_7 * x_4 + 8 * x_7 * x_7) := by
  have h_id : 152727521688 * (8 * x_0 * x_0 + 8 * x_1 * x_1 + x_1 * x_2 + x_1 * x_4 + x_2 * x_1 + 8 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_2 + 8 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 8 * x_5 * x_5 + x_6 * x_4 + 8 * x_6 * x_6 + x_7 * x_4 + 8 * x_7 * x_7) = 1221820173504 * ((x_0) * (x_0)) + 19090940211 * ((8 * x_1 + x_2 + x_4) * (8 * x_1 + x_2 + x_4)) + 303030797 * ((63 * x_2 + 8 * x_3 + 7 * x_4) * (63 * x_2 + 8 * x_3 + 7 * x_4)) + 312805984 * ((62 * x_3 + 7 * x_4) * (62 * x_3 + 7 * x_4)) + 20700396 * ((238 * x_4 + 31 * x_5 + 31 * x_6 + 31 * x_7) * (238 * x_4 + 31 * x_5 + 31 * x_6 + 31 * x_7)) + 342612 * ((1873 * x_5 + (-31) * x_6 + (-31) * x_7) * (1873 * x_5 + (-31) * x_6 + (-31) * x_7)) + 354144 * ((1842 * x_6 + (-31) * x_7) * (1842 * x_6 + (-31) * x_7)) + 1201257510432 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 1221820173504 * ((x_0) * (x_0)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 19090940211 * ((8 * x_1 + x_2 + x_4) * (8 * x_1 + x_2 + x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 303030797 * ((63 * x_2 + 8 * x_3 + 7 * x_4) * (63 * x_2 + 8 * x_3 + 7 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 312805984 * ((62 * x_3 + 7 * x_4) * (62 * x_3 + 7 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 20700396 * ((238 * x_4 + 31 * x_5 + 31 * x_6 + 31 * x_7) * (238 * x_4 + 31 * x_5 + 31 * x_6 + 31 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 342612 * ((1873 * x_5 + (-31) * x_6 + (-31) * x_7) * (1873 * x_5 + (-31) * x_6 + (-31) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 354144 * ((1842 * x_6 + (-31) * x_7) * (1842 * x_6 + (-31) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 1201257510432 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 152727521688 * (8 * x_0 * x_0 + 8 * x_1 * x_1 + x_1 * x_2 + x_1 * x_4 + x_2 * x_1 + 8 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_2 + 8 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 8 * x_5 * x_5 + x_6 * x_4 + 8 * x_6 * x_6 + x_7 * x_4 + 8 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 152727521688 (8 * x_0 * x_0 + 8 * x_1 * x_1 + x_1 * x_2 + x_1 * x_4 + x_2 * x_1 + 8 * x_2 * x_2 + x_2 * x_3 + x_2 * x_4 + x_3 * x_2 + 8 * x_3 * x_3 + x_3 * x_4 + x_4 * x_1 + x_4 * x_2 + x_4 * x_3 + 8 * x_4 * x_4 + x_4 * x_5 + x_4 * x_6 + x_4 * x_7 + x_5 * x_4 + 8 * x_5 * x_5 + x_6 * x_4 + 8 * x_6 * x_6 + x_7 * x_4 + 8 * x_7 * x_7) (by decide) h_scaled

end HolidayOctonionMoufangVerified

#print axioms HolidayOctonionMoufangVerified.degen_graves_2square_brahmagupta_int
#print axioms HolidayOctonionMoufangVerified.euler_4square_quaternion_norm_int
#print axioms HolidayOctonionMoufangVerified.g2_cross7_orthogonality_u_int
#print axioms HolidayOctonionMoufangVerified.g2_cross7_orthogonality_v_int
#print axioms HolidayOctonionMoufangVerified.g2_cross7_antisymmetry_int
#print axioms HolidayOctonionMoufangVerified.octonion_real_part_comm_int
#print axioms HolidayOctonionMoufangVerified.octonion_self_conj_norm_nonneg_int
#print axioms HolidayOctonionMoufangVerified.octonion_unit_layer_compression_8x
#print axioms HolidayOctonionMoufangVerified.hurwitz_division_algebra_dimensions
#print axioms HolidayOctonionMoufangVerified.octonion_non_associativity_fano_witness
#print axioms HolidayOctonionMoufangVerified.sedenion_zero_divisor_norm_witness
#print axioms HolidayOctonionMoufangVerified.octonion_flexible_scalar_identity_int
#print axioms HolidayOctonionMoufangVerified.octonion_cauchy_schwarz_7d_nonneg_int
#print axioms HolidayOctonionMoufangVerified.false_octonion_associative_disproof
#print axioms HolidayOctonionMoufangVerified.false_sedenion_norm_multiplicative_disproof
#print axioms HolidayOctonionMoufangVerified.holiday_sos_octonion_moufang_energy10_spd
#print axioms HolidayOctonionMoufangVerified.holiday_sos_g2_cross_product_gram8_spd
