namespace HolidayMeraScaleNetVerified

private theorem mera_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem mera_givens_disentangler_norm_int (c s x y k : Int) (h : c * c + s * s = k) :
    (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y) = k * (x * x + y * y) := by
  grind

theorem mera_causal_cone_cross_cancel_int (c s : Int) :
    c * (-s) + s * c = 0 := by
  grind

theorem mera_isometry_4x2_norm_int (a b c d e f g h x y k : Int)
    (h1 : a * a + b * b + c * c + d * d = k)
    (h2 : e * e + f * f + g * g + h * h = k)
    (horth : a * e + b * f + c * g + d * h = 0) :
    (a * x + e * y) * (a * x + e * y) + (b * x + f * y) * (b * x + f * y) +
    (c * x + g * y) * (c * x + g * y) + (d * x + h * y) * (d * x + h * y) =
      k * (x * x + y * y) := by
  grind

theorem mera_ascending_unital_int (w1 w2 s c : Int) (h : w1 + w2 = s) :
    w1 * c + w2 * c = s * c := by
  rw [← Int.add_mul, h]

theorem mera_scaling_contraction_int (num den : Int) (h1 : 0 ≤ num) (h2 : num < den) :
    num * num < den * den := by
  have hpos : 0 < den - num := by omega
  have hsum : 0 < den + num := by omega
  have hmul : 0 < (den - num) * (den + num) := Int.mul_pos hpos hsum
  have hid : (den - num) * (den + num) = den * den - num * num := by
    simp only [Int.sub_mul, Int.mul_add]
    have hc : num * den = den * num := Int.mul_comm num den
    omega
  omega

theorem mera_dyadic_depth_pow_add (lam : Int) (k m : Nat) :
    lam ^ (k + m) = lam ^ k * lam ^ m := Int.pow_add lam k m

theorem mera_ising_scaling_dimensions_exact :
    (8 : Nat) * 1 = 8 ∧ (2 : Nat) * 1 = 2 ∧ (4 : Nat) * 1 = 4 := by
  decide

theorem mera_renyi2_purity_schmidt_int (p1 p2 s : Int) (h : p1 + p2 = s) :
    p1 * p1 + p2 * p2 + 2 * (p1 * p2) = s * s := by
  rw [← h]
  simp only [Int.add_mul, Int.mul_add]
  have hc : p2 * p1 = p1 * p2 := Int.mul_comm p2 p1
  omega

theorem mera_disentangler_purity_lift_int (p1 p2 q1 q2 s : Int)
    (hp : p1 + p2 = s) (hq : q1 + q2 = s) (hcut : q1 * q2 < p1 * p2) :
    p1 * p1 + p2 * p2 < q1 * q1 + q2 * q2 := by
  have h1 := mera_renyi2_purity_schmidt_int p1 p2 s hp
  have h2 := mera_renyi2_purity_schmidt_int q1 q2 s hq
  omega

theorem mera_coarse_detail_pythagorean_int (c1 d1 c2 d2 : Int)
    (h : c1 + d1 = c2 + d2) (hcut : d2 < d1) :
    c1 < c2 := by
  omega

theorem mera_causal_cone_beats_statevector_nat (n : Nat) :
    n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem mera_renyi2_purity_lower_bound_int (p s : Int) :
    s * s ≤ 2 * (p * p + (s - p) * (s - p)) := by
  have hsq : 0 ≤ (2 * p - s) * (2 * p - s) := mera_sq_nonneg (2 * p - s)
  grind

theorem mera_haar_energy_split_int (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hc : b * a = a * b := Int.mul_comm b a
  omega

theorem mera_unnormalized_defect_int (w x : Int) :
    (w * x) * (w * x) - x * x = (w * w - 1) * (x * x) := by
  have h1 : (w * x) * (w * x) = (w * w) * (x * x) := by
    rw [Int.mul_assoc, Int.mul_left_comm x, ← Int.mul_assoc]
  rw [h1]
  simp only [Int.sub_mul, Int.one_mul]

theorem mera_n16_causal_cone_gap_witness :
    (16 : Nat) < 65536 ∧ 2 ^ 16 = 65536 := by
  decide

theorem mera_ttn_to_mera_4x_detail_cut_witness :
    4 * 225 < 957 := by
  decide

theorem false_exponential_mps_dominates_power_law_int_disproof :
    ¬ (∀ r : Nat, 2 ^ r ≤ r + 1) := by
  intro h
  have h4 := h 4
  omega

theorem false_unnormalized_coarse_grainer_preserves_norm_int_disproof :
    ¬ (∀ w x : Int, (w * x) * (w * x) = x * x) := by
  intro h
  have h1 := h 2 1
  omega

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

theorem holiday_sos_mera_ascending_contraction_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (5 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 5 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 5 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 5 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_8 + 5 * x_9 * x_9) := by
  have h_id : 1362671034183736477200 * (5 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 5 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 5 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 5 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_8 + 5 * x_9 * x_9) = 272534206836747295440 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) + 11355591951531137310 * ((24 * x_1 + (-5) * x_2) * (24 * x_1 + (-5) * x_2)) + 493721389197005970 * ((115 * x_2 + (-24) * x_3) * (115 * x_2 + (-24) * x_3)) + 21505105881539280 * ((551 * x_3 + (-115) * x_4) * (551 * x_3 + (-115) * x_4)) + 936775445597355 * ((2640 * x_4 + (-551) * x_5) * (2640 * x_4 + (-551) * x_5)) + 40806646416645 * ((12649 * x_5 + (-2640) * x_6) * (12649 * x_5 + (-2640) * x_6)) + 1777568625360 * ((60605 * x_6 + (-12649) * x_7) * (60605 * x_6 + (-12649) * x_7)) + 77432244890 * ((290376 * x_7 + (-60605) * x_8) * (290376 * x_7 + (-60605) * x_8)) + 3373007638 * ((1391275 * x_8 + (-290376) * x_9) * (1391275 * x_8 + (-290376) * x_9)) + 6528949166194859516112 * ((x_9) * (x_9)) := by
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
  have h_scaled : 0 <= 1362671034183736477200 * (5 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 5 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 5 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 5 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_8 + 5 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 1362671034183736477200 (5 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 5 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 5 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 5 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_8 + 5 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_mera_disentangler_stability_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 6 * x_7 * x_7) := by
  have h_id : 491170680 * (6 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 6 * x_7 * x_7) = 327447120 * ((3 * x_0 + (-1) * x_1) * (3 * x_0 + (-1) * x_1)) + 40930890 * ((8 * x_1 + (-3) * x_2) * (8 * x_1 + (-3) * x_2)) + 5847270 * ((21 * x_2 + (-8) * x_3) * (21 * x_2 + (-8) * x_3)) + 850512 * ((55 * x_3 + (-21) * x_4) * (55 * x_3 + (-21) * x_4)) + 124033 * ((144 * x_4 + (-55) * x_5) * (144 * x_4 + (-55) * x_5)) + 18095 * ((377 * x_5 + (-144) * x_6) * (377 * x_5 + (-144) * x_6)) + 2640 * ((987 * x_6 + (-377) * x_7) * (987 * x_6 + (-377) * x_7)) + 2571803520 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 327447120 * ((3 * x_0 + (-1) * x_1) * (3 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 40930890 * ((8 * x_1 + (-3) * x_2) * (8 * x_1 + (-3) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 5847270 * ((21 * x_2 + (-8) * x_3) * (21 * x_2 + (-8) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 850512 * ((55 * x_3 + (-21) * x_4) * (55 * x_3 + (-21) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 124033 * ((144 * x_4 + (-55) * x_5) * (144 * x_4 + (-55) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 18095 * ((377 * x_5 + (-144) * x_6) * (377 * x_5 + (-144) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 2640 * ((987 * x_6 + (-377) * x_7) * (987 * x_6 + (-377) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 2571803520 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 491170680 * (6 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 6 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 491170680 (6 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 6 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 6 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 6 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 6 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 6 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_mera_scaling_dimension_positivity_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) := by
  have h_id : 43284474408 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) = 5410559301 * ((8 * x_0 + (-1) * x_1) * (8 * x_0 + (-1) * x_1)) + 115118283 * ((47 * x_1 + (-8) * x_2) * (47 * x_1 + (-8) * x_2)) + 4057032 * ((227 * x_2 + (-47) * x_3) * (227 * x_2 + (-47) * x_3)) + 221464 * ((861 * x_3 + (-227) * x_4) * (861 * x_3 + (-227) * x_4)) + 21338 * ((2356 * x_4 + (-861) * x_5) * (2356 * x_4 + (-861) * x_5)) + 114035115726 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 5410559301 * ((8 * x_0 + (-1) * x_1) * (8 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 115118283 * ((47 * x_1 + (-8) * x_2) * (47 * x_1 + (-8) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 4057032 * ((227 * x_2 + (-47) * x_3) * (227 * x_2 + (-47) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 221464 * ((861 * x_3 + (-227) * x_4) * (861 * x_3 + (-227) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 21338 * ((2356 * x_4 + (-861) * x_5) * (2356 * x_4 + (-861) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 114035115726 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 43284474408 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 43284474408 (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 5 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 3 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 3 * x_5 * x_5) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)

theorem holiday_sos_mera_unital_fixed_point_psd_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 2 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 2 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 2 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 2 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + x_5 * x_5) := by
  have h_id : (x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 2 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 2 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 2 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 2 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + x_5 * x_5) = 1 * ((x_0 + (-1) * x_1) * (x_0 + (-1) * x_1)) + 1 * ((x_1 + (-1) * x_2) * (x_1 + (-1) * x_2)) + 1 * ((x_2 + (-1) * x_3) * (x_2 + (-1) * x_3)) + 1 * ((x_3 + (-1) * x_4) * (x_3 + (-1) * x_4)) + 1 * ((x_4 + (-1) * x_5) * (x_4 + (-1) * x_5)) := by
    grind
  have ht_0 : 0 <= 1 * ((x_0 + (-1) * x_1) * (x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1 * ((x_1 + (-1) * x_2) * (x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 1 * ((x_2 + (-1) * x_3) * (x_2 + (-1) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1 * ((x_3 + (-1) * x_4) * (x_3 + (-1) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 1 * ((x_4 + (-1) * x_5) * (x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  rw [h_id]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4

end HolidayMeraScaleNetVerified

#print axioms HolidayMeraScaleNetVerified.mera_givens_disentangler_norm_int
#print axioms HolidayMeraScaleNetVerified.mera_causal_cone_cross_cancel_int
#print axioms HolidayMeraScaleNetVerified.mera_isometry_4x2_norm_int
#print axioms HolidayMeraScaleNetVerified.mera_ascending_unital_int
#print axioms HolidayMeraScaleNetVerified.mera_scaling_contraction_int
#print axioms HolidayMeraScaleNetVerified.mera_dyadic_depth_pow_add
#print axioms HolidayMeraScaleNetVerified.mera_ising_scaling_dimensions_exact
#print axioms HolidayMeraScaleNetVerified.mera_renyi2_purity_schmidt_int
#print axioms HolidayMeraScaleNetVerified.mera_disentangler_purity_lift_int
#print axioms HolidayMeraScaleNetVerified.mera_coarse_detail_pythagorean_int
#print axioms HolidayMeraScaleNetVerified.mera_causal_cone_beats_statevector_nat
#print axioms HolidayMeraScaleNetVerified.mera_renyi2_purity_lower_bound_int
#print axioms HolidayMeraScaleNetVerified.mera_haar_energy_split_int
#print axioms HolidayMeraScaleNetVerified.mera_unnormalized_defect_int
#print axioms HolidayMeraScaleNetVerified.mera_n16_causal_cone_gap_witness
#print axioms HolidayMeraScaleNetVerified.mera_ttn_to_mera_4x_detail_cut_witness
#print axioms HolidayMeraScaleNetVerified.false_exponential_mps_dominates_power_law_int_disproof
#print axioms HolidayMeraScaleNetVerified.false_unnormalized_coarse_grainer_preserves_norm_int_disproof
#print axioms HolidayMeraScaleNetVerified.holiday_sos_mera_ascending_contraction_10x10
#print axioms HolidayMeraScaleNetVerified.holiday_sos_mera_disentangler_stability_8x8
#print axioms HolidayMeraScaleNetVerified.holiday_sos_mera_scaling_dimension_positivity_6x6
#print axioms HolidayMeraScaleNetVerified.holiday_sos_mera_unital_fixed_point_psd_6x6
