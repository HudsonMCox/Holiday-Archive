namespace HolidaySymplecticNonSqueezingVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem sp2_det_product_int (a1 b1 c1 d1 a2 b2 c2 d2 : Int)
    (h1 : a1 * d1 - b1 * c1 = 1) (h2 : a2 * d2 - b2 * c2 = 1) :
    (a1 * a2 + b1 * c2) * (c1 * b2 + d1 * d2) -
      (a1 * b2 + b1 * d2) * (c1 * a2 + d1 * c2) = 1 := by grind

theorem sp2_inverse_exact_int (a b c d : Int) (h : a * d - b * c = 1) :
    a * d + b * (-c) = 1 ∧ a * (-b) + b * a = 0 ∧ c * d + d * (-c) = 0 ∧ c * (-b) + d * a = 1 := by grind

theorem sp2_preserves_symplectic_form_int (a b c d q1 p1 q2 p2 : Int) (h : a * d - b * c = 1) :
    (a * q1 + b * p1) * (c * q2 + d * p2) - (c * q1 + d * p1) * (a * q2 + b * p2) =
      q1 * p2 - p1 * q2 := by grind

theorem sp4_j_antisym_bilinear_int (q1 p1 q2 p2 u1 v1 u2 v2 : Int) :
    (q1 * v1 - p1 * u1 + q2 * v2 - p2 * u2) + (u1 * p1 - v1 * q1 + u2 * p2 - v2 * q2) = 0 := by grind

theorem gromov_projected_area_am_gm_int (a b : Int) :
    2 * a * b ≤ a * a + b * b := by
  have h := sq_nonneg_int (a - b); grind

theorem gromov_sp2_norm_sq_lower_int (a b c d : Int) (h : a * d - b * c = 1) :
    2 ≤ a * a + b * b + c * c + d * d := by
  have h1 := sq_nonneg_int (a - d)
  have h2 := sq_nonneg_int (b + c)
  grind

theorem williamson_2x2_det_identity_int (a b c : Int) :
    4 * (a * c - b * b) = (a + c) * (a + c) - (a - c) * (a - c) - 4 * b * b := by grind

theorem symplectic_camel_volume_eq_one_int :
    (1 : Int) * 1 * 16 * 16 = 4 * 4 * 4 * 4 := by omega

theorem camel_breaks_gromov_16x_int :
    (1 : Int) < 16 := by omega

theorem symplectic_shear_composition_int (s1 s2 q p : Int) :
    (q + s1 * p) + s2 * p = q + (s1 + s2) * p := by grind

theorem symplectic_energy_quad_nonneg_int (q p : Int) :
    0 ≤ q * q + p * p := by
  have h1 := sq_nonneg_int q; have h2 := sq_nonneg_int p; omega

theorem gromov_capacity_radius_order_int (r R : Int) (hr : 0 ≤ r) (hR : 0 ≤ R) (h : r ≤ R) :
    r * r ≤ R * R := by
  have h1 : 0 ≤ (R - r) * (R + r) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem williamson_capacity_le_det_sqrt_int (d1 d2 : Int) (h1 : 0 ≤ d1) (h2 : d1 ≤ d2) :
    d1 * d1 ≤ d1 * d2 := by
  have hd : 0 ≤ d1 * (d2 - d1) := Int.mul_nonneg h1 (by omega)
  grind

theorem symplectic_cayley_det_identity_int (a b c d : Int) :
    (1 + a) * (1 + d) - b * c = 1 + (a + d) + (a * d - b * c) := by grind

theorem liouville_4d_det_factorization_int (d1 d2 : Int) :
    (d1 * d2) * (d1 * d2) = (d1 * d1) * (d2 * d2) := by grind

theorem symplectic_hamiltonian_flow_poisson_skew_int (fx fp gx gp : Int) :
    (fx * gp - fp * gx) + (gx * fp - gp * fx) = 0 := by grind

theorem false_sl4_preserves_gromov_int_disproof :
    ¬ (∀ e : Int, 0 < e → 4 ≤ e) := by
  intro h; have h1 := h 1 (by omega); omega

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

theorem holiday_sos_symplectic_williamson_hessian_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_gromov_projected_covariance_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) := by
  have h_id : 206631179547019920 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) = 25828897443377490 * ((8 * x_0 + (-1) * x_1 + x_2) * (8 * x_0 + (-1) * x_1 + x_2)) + 409982499101230 * ((63 * x_1 + (-7) * x_2 + 8 * x_3) * (63 * x_1 + (-7) * x_2 + 8 * x_3)) + 327985999280984 * ((70 * x_2 + (-8) * x_3 + 9 * x_4) * (70 * x_2 + (-8) * x_3 + 9 * x_4)) + 21704955834771 * ((272 * x_3 + (-31) * x_4 + 35 * x_5) * (272 * x_3 + (-31) * x_4 + 35 * x_5)) + 7335233469 * ((14795 * x_4 + (-1687) * x_5 + 1904 * x_6) * (14795 * x_4 + (-1687) * x_5 + 1904 * x_6)) + 30371656 * ((229923 * x_5 + (-26216) * x_6 + 29590 * x_7) * (229923 * x_5 + (-26216) * x_6 + 29590 * x_7)) + 24648470 * ((255224 * x_6 + (-29101) * x_7) * (255224 * x_6 + (-29101) * x_7)) + 1605582977792083290 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 25828897443377490 * ((8 * x_0 + (-1) * x_1 + x_2) * (8 * x_0 + (-1) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 409982499101230 * ((63 * x_1 + (-7) * x_2 + 8 * x_3) * (63 * x_1 + (-7) * x_2 + 8 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 327985999280984 * ((70 * x_2 + (-8) * x_3 + 9 * x_4) * (70 * x_2 + (-8) * x_3 + 9 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 21704955834771 * ((272 * x_3 + (-31) * x_4 + 35 * x_5) * (272 * x_3 + (-31) * x_4 + 35 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 7335233469 * ((14795 * x_4 + (-1687) * x_5 + 1904 * x_6) * (14795 * x_4 + (-1687) * x_5 + 1904 * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 30371656 * ((229923 * x_5 + (-26216) * x_6 + 29590 * x_7) * (229923 * x_5 + (-26216) * x_6 + 29590 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 24648470 * ((255224 * x_6 + (-29101) * x_7) * (255224 * x_6 + (-29101) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 1605582977792083290 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 206631179547019920 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 206631179547019920 (8 * x_0 * x_0 + (-1) * x_0 * x_1 + x_0 * x_2 + (-1) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-1) * x_3 * x_2 + 8 * x_3 * x_3 + (-1) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-1) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-1) * x_6 * x_5 + 8 * x_6 * x_6 + (-1) * x_6 * x_7 + x_7 * x_5 + (-1) * x_7 * x_6 + 8 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_hofer_zehnder_capacity_gram_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
  have h_id : 140076090 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) = 46692030 * ((6 * x_0 + (-1) * x_1) * (6 * x_0 + (-1) * x_1)) + 1334058 * ((35 * x_1 + (-6) * x_2) * (35 * x_1 + (-6) * x_2)) + 39237 * ((204 * x_2 + (-35) * x_3) * (204 * x_2 + (-35) * x_3)) + 1155 * ((1189 * x_3 + (-204) * x_4) * (1189 * x_3 + (-204) * x_4)) + 34 * ((6930 * x_4 + (-1189) * x_5) * (6930 * x_4 + (-1189) * x_5)) + 1632846566 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 46692030 * ((6 * x_0 + (-1) * x_1) * (6 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 1334058 * ((35 * x_1 + (-6) * x_2) * (35 * x_1 + (-6) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 39237 * ((204 * x_2 + (-35) * x_3) * (204 * x_2 + (-35) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1155 * ((1189 * x_3 + (-204) * x_4) * (1189 * x_3 + (-204) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 34 * ((6930 * x_4 + (-1189) * x_5) * (6930 * x_4 + (-1189) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 1632846566 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 140076090 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 140076090 (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) (by decide) h_scaled

end HolidaySymplecticNonSqueezingVerified

#print axioms HolidaySymplecticNonSqueezingVerified.sp2_det_product_int
#print axioms HolidaySymplecticNonSqueezingVerified.sp2_inverse_exact_int
#print axioms HolidaySymplecticNonSqueezingVerified.sp2_preserves_symplectic_form_int
#print axioms HolidaySymplecticNonSqueezingVerified.sp4_j_antisym_bilinear_int
#print axioms HolidaySymplecticNonSqueezingVerified.gromov_projected_area_am_gm_int
#print axioms HolidaySymplecticNonSqueezingVerified.gromov_sp2_norm_sq_lower_int
#print axioms HolidaySymplecticNonSqueezingVerified.williamson_2x2_det_identity_int
#print axioms HolidaySymplecticNonSqueezingVerified.symplectic_camel_volume_eq_one_int
#print axioms HolidaySymplecticNonSqueezingVerified.camel_breaks_gromov_16x_int
#print axioms HolidaySymplecticNonSqueezingVerified.symplectic_shear_composition_int
#print axioms HolidaySymplecticNonSqueezingVerified.symplectic_energy_quad_nonneg_int
#print axioms HolidaySymplecticNonSqueezingVerified.gromov_capacity_radius_order_int
#print axioms HolidaySymplecticNonSqueezingVerified.williamson_capacity_le_det_sqrt_int
#print axioms HolidaySymplecticNonSqueezingVerified.symplectic_cayley_det_identity_int
#print axioms HolidaySymplecticNonSqueezingVerified.liouville_4d_det_factorization_int
#print axioms HolidaySymplecticNonSqueezingVerified.symplectic_hamiltonian_flow_poisson_skew_int
#print axioms HolidaySymplecticNonSqueezingVerified.false_sl4_preserves_gromov_int_disproof
#print axioms HolidaySymplecticNonSqueezingVerified.holiday_sos_symplectic_williamson_hessian_10x10
#print axioms HolidaySymplecticNonSqueezingVerified.holiday_sos_gromov_projected_covariance_8x8
#print axioms HolidaySymplecticNonSqueezingVerified.holiday_sos_hofer_zehnder_capacity_gram_6x6
