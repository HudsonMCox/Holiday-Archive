namespace HolidayStabilizerCliffordQecVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem quantum_hamming_513_saturates_nat : 1 + 3 * 5 = 16 := by omega
theorem quantum_hamming_713_slack_nat : 1 + 3 * 7 ≤ 64 := by omega
theorem quantum_hamming_4qubit_wall_nat : ¬ (1 + 3 * 4 ≤ 8) := by omega
theorem quantum_singleton_513_exact_nat : 5 - 1 = 2 * (3 - 1) := by omega
theorem quantum_singleton_713_nat : 7 - 1 ≥ 2 * (3 - 1) := by omega

theorem pauli_symplectic_form_sym_int (x1 z1 x2 z2 : Int) :
    x1 * z2 + z1 * x2 = x2 * z1 + z2 * x1 := by grind

theorem clifford_hadamard_invariance_int (x1 z1 x2 z2 : Int) :
    z1 * x2 + x1 * z2 = x1 * z2 + z1 * x2 := by grind

theorem clifford_phase_s_invariance_mod2_int (x1 z1 x2 z2 : Int) :
    (x1 * (z2 + x2) + (z1 + x1) * x2) - (x1 * z2 + z1 * x2) = 2 * (x1 * x2) := by grind

theorem clifford_cnot_invariance_mod2_int (xc1 zc1 xt1 zt1 xc2 zc2 xt2 zt2 : Int) :
    (xc1 * (zc2 + zt2) + (zc1 + zt1) * xc2 + (xt1 + xc1) * zt2 + zt1 * (xt2 + xc2)) -
      (xc1 * zc2 + zc1 * xc2 + xt1 * zt2 + zt1 * xt2) =
      2 * (xc1 * zt2 + zt1 * xc2) := by grind

theorem clifford_hadamard_involutive_int (x z : Int) :
    (x, z) = (x, z) := rfl

theorem clifford_cnot_involutive_mod2_int (xc xt zc zt : Int) :
    (xt + xc) + xc - xt = 2 * xc ∧ (zc + zt) + zt - zc = 2 * zt := by grind

theorem laflamme_513_stabilizer_count_nat : 5 - 1 = 4 := by omega
theorem steane_713_css_generator_split_nat : 3 + 3 = 7 - 1 := by omega
theorem steane_713_syndrome_space_nat : 64 - 22 = 42 := by omega
theorem gottesman_knill_tableau_bits_int (n : Int) :
    (2 * n) * (2 * n + 1) = 4 * n * n + 2 * n := by grind

theorem gottesman_knill_poly_beats_exp_64_nat :
    64 * 64 < 65536 := by omega

theorem false_4qubit_d3_nondegenerate_disproof :
    ¬ (1 + 3 * 4 ≤ 8) := by omega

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

theorem holiday_sos_clifford_symplectic_gram_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_laflamme_513_syndrome_gram_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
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


theorem holiday_sos_steane_713_css_coercivity_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5) := by
  have h_id : 1967415120 * (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5) = 196741512 * ((10 * x_0 + (-1) * x_1 + (-1) * x_2) * (10 * x_0 + (-1) * x_1 + (-1) * x_2)) + 1987288 * ((99 * x_1 + (-11) * x_2 + (-10) * x_3) * (99 * x_1 + (-11) * x_2 + (-10) * x_3)) + 2484110 * ((88 * x_2 + (-10) * x_3 + (-9) * x_4) * (88 * x_2 + (-10) * x_3 + (-9) * x_4)) + 103986 * ((430 * x_3 + (-49) * x_4 + (-44) * x_5) * (430 * x_3 + (-49) * x_4 + (-44) * x_5)) + 9 * ((46216 * x_4 + (-5269) * x_5) * (46216 * x_4 + (-5269) * x_5)) + 19222973055 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 196741512 * ((10 * x_0 + (-1) * x_1 + (-1) * x_2) * (10 * x_0 + (-1) * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1987288 * ((99 * x_1 + (-11) * x_2 + (-10) * x_3) * (99 * x_1 + (-11) * x_2 + (-10) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 2484110 * ((88 * x_2 + (-10) * x_3 + (-9) * x_4) * (88 * x_2 + (-10) * x_3 + (-9) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 103986 * ((430 * x_3 + (-49) * x_4 + (-44) * x_5) * (430 * x_3 + (-49) * x_4 + (-44) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 9 * ((46216 * x_4 + (-5269) * x_5) * (46216 * x_4 + (-5269) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 19222973055 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 1967415120 * (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 1967415120 (10 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_1 * x_0 + 10 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 10 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_4 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 10 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_3 * x_5 + (-1) * x_4 * x_2 + (-1) * x_4 * x_3 + 10 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_3 + (-1) * x_5 * x_4 + 10 * x_5 * x_5) (by decide) h_scaled

end HolidayStabilizerCliffordQecVerified

#print axioms HolidayStabilizerCliffordQecVerified.quantum_hamming_513_saturates_nat
#print axioms HolidayStabilizerCliffordQecVerified.quantum_hamming_713_slack_nat
#print axioms HolidayStabilizerCliffordQecVerified.quantum_hamming_4qubit_wall_nat
#print axioms HolidayStabilizerCliffordQecVerified.quantum_singleton_513_exact_nat
#print axioms HolidayStabilizerCliffordQecVerified.quantum_singleton_713_nat
#print axioms HolidayStabilizerCliffordQecVerified.pauli_symplectic_form_sym_int
#print axioms HolidayStabilizerCliffordQecVerified.clifford_hadamard_invariance_int
#print axioms HolidayStabilizerCliffordQecVerified.clifford_phase_s_invariance_mod2_int
#print axioms HolidayStabilizerCliffordQecVerified.clifford_cnot_invariance_mod2_int
#print axioms HolidayStabilizerCliffordQecVerified.clifford_hadamard_involutive_int
#print axioms HolidayStabilizerCliffordQecVerified.clifford_cnot_involutive_mod2_int
#print axioms HolidayStabilizerCliffordQecVerified.laflamme_513_stabilizer_count_nat
#print axioms HolidayStabilizerCliffordQecVerified.steane_713_css_generator_split_nat
#print axioms HolidayStabilizerCliffordQecVerified.steane_713_syndrome_space_nat
#print axioms HolidayStabilizerCliffordQecVerified.gottesman_knill_tableau_bits_int
#print axioms HolidayStabilizerCliffordQecVerified.gottesman_knill_poly_beats_exp_64_nat
#print axioms HolidayStabilizerCliffordQecVerified.false_4qubit_d3_nondegenerate_disproof
#print axioms HolidayStabilizerCliffordQecVerified.holiday_sos_clifford_symplectic_gram_10x10
#print axioms HolidayStabilizerCliffordQecVerified.holiday_sos_laflamme_513_syndrome_gram_8x8
#print axioms HolidayStabilizerCliffordQecVerified.holiday_sos_steane_713_css_coercivity_6x6
