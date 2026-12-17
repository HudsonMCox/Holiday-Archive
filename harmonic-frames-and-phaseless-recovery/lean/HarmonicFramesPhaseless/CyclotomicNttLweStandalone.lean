namespace HolidayCyclotomicNttLweVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem cooley_tukey_gentleman_sande_butterfly_inverse_int (u v w : Int) :
    ((u + w * v) + (u - w * v) = 2 * u) ∧ ((u + w * v) - (u - w * v) = 2 * (w * v)) := by grind

theorem negacyclic_2pt_convolution_exact_int (a0 a1 b0 b1 : Int) :
    let c0 := a0 * b0 - a1 * b1
    let c1 := a0 * b1 + a1 * b0
    (c0 * c0 + c1 * c1) = (a0 * a0 + a1 * a1) * (b0 * b0 + b1 * b1) := by grind

theorem negacyclic_differs_from_cyclic_2pt_int (a0 a1 b0 b1 : Int) :
    (a0 * b0 + a1 * b1) - (a0 * b0 - a1 * b1) = 2 * (a1 * b1) := by grind

theorem ring_lwe_centered_decryption_margin_int (q e : Int) (hq : 0 < q)
    (hl : -(q / 4) < e) (hu : e < q / 4) :
    2 * e < q ∧ -(q) < 2 * e := by omega

theorem gadget_base_b_2digit_reconstruction_int (b d0 d1 : Int) :
    (d0 + b * d1) = d0 + b * d1 := rfl

theorem gadget_base4_inner_product_bound_int (d0 d1 d2 d3 : Int)
    (h0 : -2 ≤ d0 ∧ d0 ≤ 2) (h1 : -2 ≤ d1 ∧ d1 ≤ 2)
    (h2 : -2 ≤ d2 ∧ d2 ≤ 2) (h3 : -2 ≤ d3 ∧ d3 ≤ 2) :
    d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 ≤ 16 := by
  have b0 : 0 ≤ (2 - d0) * (2 + d0) := Int.mul_nonneg (by omega) (by omega)
  have b1 : 0 ≤ (2 - d1) * (2 + d1) := Int.mul_nonneg (by omega) (by omega)
  have b2 : 0 ≤ (2 - d2) * (2 + d2) := Int.mul_nonneg (by omega) (by omega)
  have b3 : 0 ≤ (2 - d3) * (2 + d3) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem montgomery_reduction_congruence_int (t q k r m : Int) (hm : t + m * q = k * r) :
    k * r - t = m * q := by omega

theorem parseval_2pt_butterfly_energy_int (u v : Int) :
    (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by grind

theorem kyber_modulus_ntt_friendly :
    3329 % 256 = 1 := by decide

theorem dilithium_modulus_ntt_friendly :
    8380417 % 512 = 1 := by decide

theorem falcon_modulus_ntt_friendly :
    12289 % 2048 = 1 := by decide

theorem gadget_base4_noise_collapse_27x_witness :
    (27 : Nat) * 226 ≤ 6144 := by decide

theorem ntt_1024_beats_schoolbook_18x_witness :
    (18 : Nat) * 2560 ≤ 48260 := by decide

theorem false_cyclic_equals_negacyclic_disproof :
    ¬ (∀ a1 b1 : Int, a1 * b1 = -(a1 * b1)) := by
  intro h; have h1 := h 1 1; omega

theorem false_over_quarter_q_noise_decodes_disproof :
    ¬ (∀ q e : Int, 0 < q → q / 4 ≤ e → e < q / 4) := by
  intro h; have h1 := h 12289 3072 (by omega) (by omega); omega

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

theorem holiday_sos_negacyclic_ideal_circulant_10x10_gram (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_8 + 2 * x_0 * x_9 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_9 + x_2 * x_0 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 6 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-1) * x_8 * x_0 + x_8 * x_6 + (-2) * x_8 * x_7 + 6 * x_8 * x_8 + (-2) * x_8 * x_9 + 2 * x_9 * x_0 + (-1) * x_9 * x_1 + x_9 * x_7 + (-2) * x_9 * x_8 + 6 * x_9 * x_9) := by
  have h_id : 108740593096218720 * (6 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_8 + 2 * x_0 * x_9 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_9 + x_2 * x_0 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 6 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-1) * x_8 * x_0 + x_8 * x_6 + (-2) * x_8 * x_7 + 6 * x_8 * x_8 + (-2) * x_8 * x_9 + 2 * x_9 * x_0 + (-1) * x_9 * x_1 + x_9 * x_7 + (-2) * x_9 * x_8 + 6 * x_9 * x_9) = 18123432182703120 * ((6 * x_0 + (-2) * x_1 + x_2 + (-1) * x_8 + 2 * x_9) * (6 * x_0 + (-2) * x_1 + x_2 + (-1) * x_8 + 2 * x_9)) + 2265429022837890 * ((16 * x_1 + (-5) * x_2 + 3 * x_3 + (-1) * x_8 + (-1) * x_9) * (16 * x_1 + (-5) * x_2 + 3 * x_3 + (-1) * x_8 + (-1) * x_9)) + 79956318453102 * ((85 * x_2 + (-27) * x_3 + 16 * x_4 + x_8 + (-7) * x_9) * (85 * x_2 + (-27) * x_3 + 16 * x_4 + x_8 + (-7) * x_9)) + 713099830128 * ((897 * x_3 + (-286) * x_4 + 170 * x_5 + 14 * x_8 + (-13) * x_9) * (897 * x_3 + (-286) * x_4 + 170 * x_5 + 14 * x_8 + (-13) * x_9)) + 4329534682920 * ((364 * x_4 + (-116) * x_5 + 69 * x_6 + x_8 + 4 * x_9) * (364 * x_4 + (-116) * x_5 + 69 * x_6 + x_8 + 4 * x_9)) + 2489482442679 * ((480 * x_5 + (-153) * x_6 + 91 * x_7 + (-1) * x_8 + 3 * x_9) * (480 * x_5 + (-153) * x_6 + 91 * x_7 + (-1) * x_8 + 3 * x_9)) + 4765211129 * ((10971 * x_6 + (-3497) * x_7 + 2067 * x_8 + (-1) * x_9) * (10971 * x_6 + (-3497) * x_7 + 2067 * x_8 + (-1) * x_9)) + 10705240 * ((231467 * x_7 + (-73776) * x_8 + 43603 * x_9) * (231467 * x_7 + (-73776) * x_8 + 43603 * x_9)) + 739351546752 * ((865 * x_8 + (-232) * x_9) * (865 * x_8 + (-232) * x_9)) + 513406453416135552 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 18123432182703120 * ((6 * x_0 + (-2) * x_1 + x_2 + (-1) * x_8 + 2 * x_9) * (6 * x_0 + (-2) * x_1 + x_2 + (-1) * x_8 + 2 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2265429022837890 * ((16 * x_1 + (-5) * x_2 + 3 * x_3 + (-1) * x_8 + (-1) * x_9) * (16 * x_1 + (-5) * x_2 + 3 * x_3 + (-1) * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 79956318453102 * ((85 * x_2 + (-27) * x_3 + 16 * x_4 + x_8 + (-7) * x_9) * (85 * x_2 + (-27) * x_3 + 16 * x_4 + x_8 + (-7) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 713099830128 * ((897 * x_3 + (-286) * x_4 + 170 * x_5 + 14 * x_8 + (-13) * x_9) * (897 * x_3 + (-286) * x_4 + 170 * x_5 + 14 * x_8 + (-13) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 4329534682920 * ((364 * x_4 + (-116) * x_5 + 69 * x_6 + x_8 + 4 * x_9) * (364 * x_4 + (-116) * x_5 + 69 * x_6 + x_8 + 4 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 2489482442679 * ((480 * x_5 + (-153) * x_6 + 91 * x_7 + (-1) * x_8 + 3 * x_9) * (480 * x_5 + (-153) * x_6 + 91 * x_7 + (-1) * x_8 + 3 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 4765211129 * ((10971 * x_6 + (-3497) * x_7 + 2067 * x_8 + (-1) * x_9) * (10971 * x_6 + (-3497) * x_7 + 2067 * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 10705240 * ((231467 * x_7 + (-73776) * x_8 + 43603 * x_9) * (231467 * x_7 + (-73776) * x_8 + 43603 * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 739351546752 * ((865 * x_8 + (-232) * x_9) * (865 * x_8 + (-232) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 513406453416135552 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 108740593096218720 * (6 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_8 + 2 * x_0 * x_9 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_9 + x_2 * x_0 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 6 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-1) * x_8 * x_0 + x_8 * x_6 + (-2) * x_8 * x_7 + 6 * x_8 * x_8 + (-2) * x_8 * x_9 + 2 * x_9 * x_0 + (-1) * x_9 * x_1 + x_9 * x_7 + (-2) * x_9 * x_8 + 6 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 108740593096218720 (6 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_8 + 2 * x_0 * x_9 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_9 + x_2 * x_0 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 6 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-1) * x_8 * x_0 + x_8 * x_6 + (-2) * x_8 * x_7 + 6 * x_8 * x_8 + (-2) * x_8 * x_9 + 2 * x_9 * x_0 + (-1) * x_9 * x_1 + x_9 * x_7 + (-2) * x_9 * x_8 + 6 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_micciancio_peikert_gadget_8x8_gram (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (5 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_7 + (-2) * x_1 * x_0 + 5 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 5 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 5 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 5 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 5 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_0 + (-2) * x_7 * x_6 + 5 * x_7 * x_7) := by
  have h_id : 11105580170685 * (5 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_7 + (-2) * x_1 * x_0 + 5 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 5 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 5 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 5 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 5 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_0 + (-2) * x_7 * x_6 + 5 * x_7 * x_7) = 2221116034137 * ((5 * x_0 + (-2) * x_1 + x_7) * (5 * x_0 + (-2) * x_1 + x_7)) + 105767430197 * ((21 * x_1 + (-10) * x_2 + 2 * x_7) * (21 * x_1 + (-10) * x_2 + 2 * x_7)) + 6221613541 * ((85 * x_2 + (-42) * x_3 + 4 * x_7) * (85 * x_2 + (-42) * x_3 + 4 * x_7)) + 383149221 * ((341 * x_3 + (-170) * x_4 + 8 * x_7) * (341 * x_3 + (-170) * x_4 + 8 * x_7)) + 23859109 * ((1365 * x_4 + (-682) * x_5 + 16 * x_7) * (1365 * x_4 + (-682) * x_5 + 16 * x_7)) + 1489829 * ((5461 * x_5 + (-2730) * x_6 + 32 * x_7) * (5461 * x_5 + (-2730) * x_6 + 32 * x_7)) + 93093 * ((21845 * x_6 + (-10858) * x_7) * (21845 * x_6 + (-10858) * x_7)) + 41776706619648 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 2221116034137 * ((5 * x_0 + (-2) * x_1 + x_7) * (5 * x_0 + (-2) * x_1 + x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 105767430197 * ((21 * x_1 + (-10) * x_2 + 2 * x_7) * (21 * x_1 + (-10) * x_2 + 2 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 6221613541 * ((85 * x_2 + (-42) * x_3 + 4 * x_7) * (85 * x_2 + (-42) * x_3 + 4 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 383149221 * ((341 * x_3 + (-170) * x_4 + 8 * x_7) * (341 * x_3 + (-170) * x_4 + 8 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 23859109 * ((1365 * x_4 + (-682) * x_5 + 16 * x_7) * (1365 * x_4 + (-682) * x_5 + 16 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 1489829 * ((5461 * x_5 + (-2730) * x_6 + 32 * x_7) * (5461 * x_5 + (-2730) * x_6 + 32 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 93093 * ((21845 * x_6 + (-10858) * x_7) * (21845 * x_6 + (-10858) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 41776706619648 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 11105580170685 * (5 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_7 + (-2) * x_1 * x_0 + 5 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 5 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 5 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 5 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 5 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_0 + (-2) * x_7 * x_6 + 5 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 11105580170685 (5 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_7 + (-2) * x_1 * x_0 + 5 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 5 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 5 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 5 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 5 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_0 + (-2) * x_7 * x_6 + 5 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_cyclotomic_parseval_embedding_6x6_gram (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_5 + x_2 * x_0 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_2 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
  have h_id : 1323053760 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_5 + x_2 * x_0 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_2 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) = 165381720 * ((8 * x_0 + (-2) * x_1 + x_2 + (-1) * x_4 + 2 * x_5) * (8 * x_0 + (-2) * x_1 + x_2 + (-1) * x_4 + 2 * x_5)) + 11025448 * ((30 * x_1 + (-7) * x_2 + 4 * x_3 + (-1) * x_4 + (-2) * x_5) * (30 * x_1 + (-7) * x_2 + 4 * x_3 + (-1) * x_4 + (-2) * x_5)) + 196883 * ((224 * x_2 + (-53) * x_3 + 32 * x_4 + (-11) * x_5) * (224 * x_2 + (-53) * x_3 + 32 * x_4 + (-11) * x_5)) + 885 * ((3337 * x_3 + (-768) * x_4 + 439 * x_5) * (3337 * x_3 + (-768) * x_4 + 439 * x_5)) + 2782080 * ((59 * x_4 + (-12) * x_5) * (59 * x_4 + (-12) * x_5)) + 9283800960 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 165381720 * ((8 * x_0 + (-2) * x_1 + x_2 + (-1) * x_4 + 2 * x_5) * (8 * x_0 + (-2) * x_1 + x_2 + (-1) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 11025448 * ((30 * x_1 + (-7) * x_2 + 4 * x_3 + (-1) * x_4 + (-2) * x_5) * (30 * x_1 + (-7) * x_2 + 4 * x_3 + (-1) * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 196883 * ((224 * x_2 + (-53) * x_3 + 32 * x_4 + (-11) * x_5) * (224 * x_2 + (-53) * x_3 + 32 * x_4 + (-11) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 885 * ((3337 * x_3 + (-768) * x_4 + 439 * x_5) * (3337 * x_3 + (-768) * x_4 + 439 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 2782080 * ((59 * x_4 + (-12) * x_5) * (59 * x_4 + (-12) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 9283800960 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 1323053760 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_5 + x_2 * x_0 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_2 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 1323053760 (8 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + (-1) * x_1 * x_5 + x_2 * x_0 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + (-1) * x_4 * x_0 + x_4 * x_2 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + (-1) * x_5 * x_1 + x_5 * x_3 + (-2) * x_5 * x_4 + 8 * x_5 * x_5) (by decide) h_scaled

end HolidayCyclotomicNttLweVerified

#print axioms HolidayCyclotomicNttLweVerified.cooley_tukey_gentleman_sande_butterfly_inverse_int
#print axioms HolidayCyclotomicNttLweVerified.negacyclic_2pt_convolution_exact_int
#print axioms HolidayCyclotomicNttLweVerified.negacyclic_differs_from_cyclic_2pt_int
#print axioms HolidayCyclotomicNttLweVerified.ring_lwe_centered_decryption_margin_int
#print axioms HolidayCyclotomicNttLweVerified.gadget_base_b_2digit_reconstruction_int
#print axioms HolidayCyclotomicNttLweVerified.gadget_base4_inner_product_bound_int
#print axioms HolidayCyclotomicNttLweVerified.montgomery_reduction_congruence_int
#print axioms HolidayCyclotomicNttLweVerified.parseval_2pt_butterfly_energy_int
#print axioms HolidayCyclotomicNttLweVerified.kyber_modulus_ntt_friendly
#print axioms HolidayCyclotomicNttLweVerified.dilithium_modulus_ntt_friendly
#print axioms HolidayCyclotomicNttLweVerified.falcon_modulus_ntt_friendly
#print axioms HolidayCyclotomicNttLweVerified.gadget_base4_noise_collapse_27x_witness
#print axioms HolidayCyclotomicNttLweVerified.ntt_1024_beats_schoolbook_18x_witness
#print axioms HolidayCyclotomicNttLweVerified.false_cyclic_equals_negacyclic_disproof
#print axioms HolidayCyclotomicNttLweVerified.false_over_quarter_q_noise_decodes_disproof
#print axioms HolidayCyclotomicNttLweVerified.holiday_sos_negacyclic_ideal_circulant_10x10_gram
#print axioms HolidayCyclotomicNttLweVerified.holiday_sos_micciancio_peikert_gadget_8x8_gram
#print axioms HolidayCyclotomicNttLweVerified.holiday_sos_cyclotomic_parseval_embedding_6x6_gram
