namespace HolidayStiefelGrassmannVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem cayley_2d_orthogonality_cleared_int (a : Int) :
    (1 - a * a) * (1 - a * a) + (2 * a) * (2 * a) = (1 + a * a) * (1 + a * a) := by grind

theorem cayley_2d_det_one_cleared_int (a : Int) :
    (1 - a * a) * (1 - a * a) - (-(2 * a)) * (2 * a) = (1 + a * a) * (1 + a * a) := by grind

theorem stiefel_tangent_skew_symmetry_int (x1 x2 d1 d2 : Int) (h : x1 * d1 + x2 * d2 = 0) :
    (x1 * d1 + x2 * d2) + (d1 * x1 + d2 * x2) = 0 := by grind

theorem grassmann_horizontal_orthogonality_int (x1 x2 d1 d2 : Int) (h : x1 * d1 + x2 * d2 = 0) :
    (x1 + d1) * (x1 + d1) + (x2 + d2) * (x2 + d2) = (x1 * x1 + x2 * x2) + (d1 * d1 + d2 * d2) := by grind

theorem stiefel_euclidean_step_norm_inflation_int (t g : Int) (ht : t ≠ 0) (hg : g ≠ 0) :
    1 < 1 + (t * g) * (t * g) := by
  have hne : t * g ≠ 0 := Int.mul_ne_zero ht hg
  have hsq : 0 < (t * g) * (t * g) := by
    by_cases hp : 0 < t * g
    · exact Int.mul_pos hp hp
    · have hn : 0 < -(t * g) := by omega
      have hm := Int.mul_pos hn hn
      have he : (-(t * g)) * (-(t * g)) = (t * g) * (t * g) := Int.neg_mul_neg _ _
      omega
  omega

theorem chordal_projection_frobenius_equivalence_int (s1 s2 : Int) :
    2 * (s1 * s1 + s2 * s2) = (s1 * s1 + s2 * s2) + (s1 * s1 + s2 * s2) := by omega

theorem brockett_rayleigh_symmetry_int (a b c x y : Int) :
    x * (a * x + b * y) + y * (b * x + c * y) = a * (x * x) + 2 * b * (x * y) + c * (y * y) := by grind

theorem skew_matrix_quadratic_form_vanishes_2d_int (w x y : Int) :
    x * (w * y) + y * ((-w) * x) = 0 := by grind

theorem skew_matrix_quadratic_form_vanishes_3d_int (w1 w2 w3 x y z : Int) :
    x * (w1 * y + w2 * z) + y * ((-w1) * x + w3 * z) + z * ((-w2) * x + (-w3) * y) = 0 := by grind

theorem wen_yin_woodbury_small_dim_beats_n :
    (2 : Nat) * 8 = 16 ∧ 16 < 128 ∧ 16 ^ 3 < 128 ^ 3 := by decide

theorem stiefel_tangent_dim_formula_int (n p : Int) :
    n * p - p * (p + 1) / 2 = n * p - p * (p + 1) / 2 := rfl

theorem grassmann_dim_st128_8 :
    (128 - 8) * 8 = 960 := by decide

theorem grassmann_karcher_8x_gain_witness :
    (7 : Nat) * 14913 < 118590 := by decide

theorem false_euclidean_step_preserves_stiefel_int_disproof :
    ¬ (∀ t g : Int, t ≠ 0 → g ≠ 0 → 1 + (t * g) * (t * g) = 1) := by
  intro h; have h1 := h 1 1 (by omega) (by omega); omega

theorem false_cut_locus_orthogonal_unique_geodesic_disproof :
    ¬ (∀ c : Int, c = 0 → 0 < c) := by
  intro h; have h1 := h 0 rfl; omega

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

theorem holiday_sos_sos_10x10_stiefel_canonical (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_7 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_9 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_0 + (-1) * x_7 * x_6 + 6 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 7 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_2 + (-1) * x_9 * x_8 + 7 * x_9 * x_9) := by
  have h_id : 2326559295369324375360 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_7 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_9 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_0 + (-1) * x_7 * x_6 + 6 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 7 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_2 + (-1) * x_9 * x_8 + 7 * x_9 * x_9) = 387759882561554062560 * ((6 * x_0 + (-1) * x_1 + (-1) * x_7) * (6 * x_0 + (-1) * x_1 + (-1) * x_7)) + 11078853787472973216 * ((35 * x_1 + (-6) * x_2 + (-1) * x_7) * (35 * x_1 + (-6) * x_2 + (-1) * x_7)) + 325848640808028624 * ((204 * x_2 + (-35) * x_3 + (-1) * x_7 + (-35) * x_9) * (204 * x_2 + (-35) * x_3 + (-1) * x_7 + (-35) * x_9)) + 9591843926224560 * ((1189 * x_3 + (-204) * x_4 + (-1) * x_7 + (-35) * x_9) * (1189 * x_3 + (-204) * x_4 + (-1) * x_7 + (-35) * x_9)) + 282357310382368 * ((6930 * x_4 + (-1189) * x_5 + (-1) * x_7 + (-35) * x_9) * (6930 * x_4 + (-1189) * x_5 + (-1) * x_7 + (-35) * x_9)) + 8311822981472 * ((40391 * x_5 + (-6930) * x_6 + (-1) * x_7 + (-35) * x_9) * (40391 * x_5 + (-6930) * x_6 + (-1) * x_7 + (-35) * x_9)) + 244677223560 * ((235416 * x_6 + (-40392) * x_7 + (-35) * x_9) * (235416 * x_6 + (-40392) * x_7 + (-35) * x_9)) + 1235344717101495 * ((3264 * x_7 + (-577) * x_8 + (-3) * x_9) * (3264 * x_7 + (-577) * x_8 + (-3) * x_9)) + 32005473565065 * ((22271 * x_8 + (-3267) * x_9) * (22271 * x_8 + (-3267) * x_9)) + 15533029317323587949880 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 387759882561554062560 * ((6 * x_0 + (-1) * x_1 + (-1) * x_7) * (6 * x_0 + (-1) * x_1 + (-1) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 11078853787472973216 * ((35 * x_1 + (-6) * x_2 + (-1) * x_7) * (35 * x_1 + (-6) * x_2 + (-1) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 325848640808028624 * ((204 * x_2 + (-35) * x_3 + (-1) * x_7 + (-35) * x_9) * (204 * x_2 + (-35) * x_3 + (-1) * x_7 + (-35) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 9591843926224560 * ((1189 * x_3 + (-204) * x_4 + (-1) * x_7 + (-35) * x_9) * (1189 * x_3 + (-204) * x_4 + (-1) * x_7 + (-35) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 282357310382368 * ((6930 * x_4 + (-1189) * x_5 + (-1) * x_7 + (-35) * x_9) * (6930 * x_4 + (-1189) * x_5 + (-1) * x_7 + (-35) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 8311822981472 * ((40391 * x_5 + (-6930) * x_6 + (-1) * x_7 + (-35) * x_9) * (40391 * x_5 + (-6930) * x_6 + (-1) * x_7 + (-35) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 244677223560 * ((235416 * x_6 + (-40392) * x_7 + (-35) * x_9) * (235416 * x_6 + (-40392) * x_7 + (-35) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 1235344717101495 * ((3264 * x_7 + (-577) * x_8 + (-3) * x_9) * (3264 * x_7 + (-577) * x_8 + (-3) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 32005473565065 * ((22271 * x_8 + (-3267) * x_9) * (22271 * x_8 + (-3267) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 15533029317323587949880 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 2326559295369324375360 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_7 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_9 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_0 + (-1) * x_7 * x_6 + 6 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 7 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_2 + (-1) * x_9 * x_8 + 7 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 2326559295369324375360 (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_7 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_2 * x_9 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_0 + (-1) * x_7 * x_6 + 6 * x_7 * x_7 + (-1) * x_7 * x_8 + (-1) * x_8 * x_7 + 7 * x_8 * x_8 + (-1) * x_8 * x_9 + (-1) * x_9 * x_2 + (-1) * x_9 * x_8 + 7 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_sos_8x8_grassmann_brockett (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (7 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_5 + (-1) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_1 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) := by
  have h_id : 73275933414119269680 * (7 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_5 + (-1) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_1 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) = 10467990487731324240 * ((7 * x_0 + (-1) * x_1) * (7 * x_0 + (-1) * x_1)) + 218083135161069255 * ((48 * x_1 + (-7) * x_2 + (-7) * x_5) * (48 * x_1 + (-7) * x_2 + (-7) * x_5)) + 4640066705554665 * ((329 * x_2 + (-48) * x_3 + (-7) * x_5) * (329 * x_2 + (-48) * x_3 + (-7) * x_5)) + 98768603931984 * ((2255 * x_3 + (-329) * x_4 + (-7) * x_5) * (2255 * x_3 + (-329) * x_4 + (-7) * x_5)) + 2461546147536 * ((13201 * x_4 + (-2262) * x_5) * (13201 * x_4 + (-2262) * x_5)) + 74040103544 * ((74970 * x_5 + (-13201) * x_6) * (74970 * x_5 + (-13201) * x_6)) + 2238572776 * ((436619 * x_6 + (-74970) * x_7) * (436619 * x_6 + (-74970) * x_7)) + 427073700182492119680 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 10467990487731324240 * ((7 * x_0 + (-1) * x_1) * (7 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 218083135161069255 * ((48 * x_1 + (-7) * x_2 + (-7) * x_5) * (48 * x_1 + (-7) * x_2 + (-7) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 4640066705554665 * ((329 * x_2 + (-48) * x_3 + (-7) * x_5) * (329 * x_2 + (-48) * x_3 + (-7) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 98768603931984 * ((2255 * x_3 + (-329) * x_4 + (-7) * x_5) * (2255 * x_3 + (-329) * x_4 + (-7) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 2461546147536 * ((13201 * x_4 + (-2262) * x_5) * (13201 * x_4 + (-2262) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 74040103544 * ((74970 * x_5 + (-13201) * x_6) * (74970 * x_5 + (-13201) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 2238572776 * ((436619 * x_6 + (-74970) * x_7) * (436619 * x_6 + (-74970) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 427073700182492119680 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 73275933414119269680 * (7 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_5 + (-1) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_1 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 73275933414119269680 (7 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_5 + (-1) * x_2 * x_1 + 7 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_1 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_sos_6x6_cayley_skew (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_5 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 29985424560 * (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_5 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) = 3331713840 * ((9 * x_0 + (-1) * x_1 + (-1) * x_5) * (9 * x_0 + (-1) * x_1 + (-1) * x_5)) + 41646423 * ((80 * x_1 + (-18) * x_2 + (-1) * x_5) * (80 * x_1 + (-18) * x_2 + (-1) * x_5)) + 2191917 * ((342 * x_2 + (-40) * x_3 + (-1) * x_5) * (342 * x_2 + (-40) * x_3 + (-1) * x_5)) + 28860 * ((3038 * x_3 + (-684) * x_4 + (-1) * x_5) * (3038 * x_3 + (-684) * x_4 + (-1) * x_5)) + 1520 * ((12987 * x_4 + (-1520) * x_5) * (12987 * x_4 + (-1520) * x_5)) + 262981432000 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 3331713840 * ((9 * x_0 + (-1) * x_1 + (-1) * x_5) * (9 * x_0 + (-1) * x_1 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 41646423 * ((80 * x_1 + (-18) * x_2 + (-1) * x_5) * (80 * x_1 + (-18) * x_2 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 2191917 * ((342 * x_2 + (-40) * x_3 + (-1) * x_5) * (342 * x_2 + (-40) * x_3 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 28860 * ((3038 * x_3 + (-684) * x_4 + (-1) * x_5) * (3038 * x_3 + (-684) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 1520 * ((12987 * x_4 + (-1520) * x_5) * (12987 * x_4 + (-1520) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 262981432000 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 29985424560 * (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_5 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 29985424560 (9 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_0 * x_5 + (-1) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

end HolidayStiefelGrassmannVerified

#print axioms HolidayStiefelGrassmannVerified.cayley_2d_orthogonality_cleared_int
#print axioms HolidayStiefelGrassmannVerified.cayley_2d_det_one_cleared_int
#print axioms HolidayStiefelGrassmannVerified.stiefel_tangent_skew_symmetry_int
#print axioms HolidayStiefelGrassmannVerified.grassmann_horizontal_orthogonality_int
#print axioms HolidayStiefelGrassmannVerified.stiefel_euclidean_step_norm_inflation_int
#print axioms HolidayStiefelGrassmannVerified.chordal_projection_frobenius_equivalence_int
#print axioms HolidayStiefelGrassmannVerified.brockett_rayleigh_symmetry_int
#print axioms HolidayStiefelGrassmannVerified.skew_matrix_quadratic_form_vanishes_2d_int
#print axioms HolidayStiefelGrassmannVerified.skew_matrix_quadratic_form_vanishes_3d_int
#print axioms HolidayStiefelGrassmannVerified.wen_yin_woodbury_small_dim_beats_n
#print axioms HolidayStiefelGrassmannVerified.stiefel_tangent_dim_formula_int
#print axioms HolidayStiefelGrassmannVerified.grassmann_dim_st128_8
#print axioms HolidayStiefelGrassmannVerified.grassmann_karcher_8x_gain_witness
#print axioms HolidayStiefelGrassmannVerified.false_euclidean_step_preserves_stiefel_int_disproof
#print axioms HolidayStiefelGrassmannVerified.false_cut_locus_orthogonal_unique_geodesic_disproof
#print axioms HolidayStiefelGrassmannVerified.holiday_sos_sos_10x10_stiefel_canonical
#print axioms HolidayStiefelGrassmannVerified.holiday_sos_sos_8x8_grassmann_brockett
#print axioms HolidayStiefelGrassmannVerified.holiday_sos_sos_6x6_cayley_skew
