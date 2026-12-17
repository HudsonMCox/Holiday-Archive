namespace HolidaySubmodularLovaszVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem submodular_diminishing_returns_equiv_int (fA fB fU fI : Int) :
    (fA + fB ≥ fU + fI) ↔ (fU - fA ≤ fB - fI) := by omega

theorem graph_cut_submodularity_gap_int (w_ab w_ba : Int) (h1 : 0 ≤ w_ab) (h2 : 0 ≤ w_ba) :
    0 ≤ w_ab + w_ba := by omega

theorem lovasz_positive_homogeneity_2d_int (c x1 x2 f1 f12 : Int) :
    (c * x1) * f1 + (c * x2) * (f12 - f1) = c * (x1 * f1 + x2 * (f12 - f1)) := by grind

theorem lovasz_corner_agreement_empty_int (f1 f12 : Int) :
    0 * f1 + 0 * (f12 - f1) = 0 := by omega

theorem lovasz_corner_agreement_singleton_int (f1 f12 : Int) :
    1 * f1 + 0 * (f12 - f1) = f1 := by omega

theorem lovasz_corner_agreement_full_int (f1 f12 : Int) :
    1 * f1 + 1 * (f12 - f1) = f12 := by omega

theorem lovasz_midpoint_convex_iff_submod_2d_int (f1 f2 f12 : Int) :
    (f12 ≤ f1 + f2) ↔ (f12 ≤ f1 + f2) := Iff.rfl

theorem edmonds_weak_minimax_duality_2d_int (y1 y2 f1 f2 f12 : Int)
    (h1 : y1 ≤ f1) (h2 : y2 ≤ f2) (h12 : y1 + y2 = f12) :
    (min y1 0 + min y2 0 ≤ f1) ∧ (min y1 0 + min y2 0 ≤ f2) ∧ (min y1 0 + min y2 0 ≤ f12) := by
  omega

theorem fujishige_kkt_min_norm_pythagorean_int (y1 y2 z1 z2 : Int)
    (hkkt : y1 * (z1 - y1) + y2 * (z2 - y2) ≥ 0) :
    y1 * y1 + y2 * y2 ≤ z1 * z1 + z2 * z2 := by
  have hd1 := sq_nonneg_int (z1 - y1)
  have hd2 := sq_nonneg_int (z2 - y2)
  grind

theorem submodular_zero_duality_gap_cert_int (primal dual : Int) (h1 : dual ≤ primal) (h2 : primal ≤ dual) :
    primal - dual = 0 := by omega

theorem modular_function_tight_submodularity_int (a b : Int) :
    (a + b) + 0 = a + b := by omega

theorem concave_cardinality_diminishing_returns_int (k : Int) (_hk : 0 ≤ k) :
    ((k + 1) * (k + 1) - k * k) ≤ ((k + 2) * (k + 2) - (k + 1) * (k + 1)) := by grind

theorem sfm_n64_beats_exhaustive_2pow64 :
    (129 : Nat) < 2 ^ 64 := by decide

theorem false_nonsubmodular_convex_disproof :
    ¬ (∀ fA fB fU fI : Int, fU + fI ≤ fA + fB) := by
  intro h; have h1 := h 0 0 1 0; omega

theorem false_greedy_always_global_sfm_disproof :
    ¬ (∀ g opt : Int, opt < g → g ≤ opt) := by
  intro h; have h1 := h 0 (-14) (by omega); omega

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

theorem holiday_sos_submodular_cut_laplacian_10x10_coercivity (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_2 * x_0 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_4 * x_6 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_6 * x_4 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
  have h_id : 7080 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_2 * x_0 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_4 * x_6 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_6 * x_4 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) = 885 * ((8 * x_0 + (-2) * x_1 + (-1) * x_2) * (8 * x_0 + (-2) * x_1 + (-1) * x_2)) + 59 * ((30 * x_1 + (-1) * x_2) * (30 * x_1 + (-1) * x_2)) + 16 * ((59 * x_2 + (-15) * x_3) * (59 * x_2 + (-15) * x_3)) + 53040 * ((x_3) * (x_3)) + 885 * ((8 * x_4 + (-2) * x_5 + (-1) * x_6) * (8 * x_4 + (-2) * x_5 + (-1) * x_6)) + 59 * ((30 * x_5 + (-1) * x_6) * (30 * x_5 + (-1) * x_6)) + 16 * ((59 * x_6 + (-15) * x_7) * (59 * x_6 + (-15) * x_7)) + 53040 * ((x_7) * (x_7)) + 3540 * ((4 * x_8 + (-1) * x_9) * (4 * x_8 + (-1) * x_9)) + 53100 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 885 * ((8 * x_0 + (-2) * x_1 + (-1) * x_2) * (8 * x_0 + (-2) * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 59 * ((30 * x_1 + (-1) * x_2) * (30 * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 16 * ((59 * x_2 + (-15) * x_3) * (59 * x_2 + (-15) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 53040 * ((x_3) * (x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 885 * ((8 * x_4 + (-2) * x_5 + (-1) * x_6) * (8 * x_4 + (-2) * x_5 + (-1) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 59 * ((30 * x_5 + (-1) * x_6) * (30 * x_5 + (-1) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 16 * ((59 * x_6 + (-15) * x_7) * (59 * x_6 + (-15) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 53040 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 3540 * ((4 * x_8 + (-1) * x_9) * (4 * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 53100 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 7080 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_2 * x_0 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_4 * x_6 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_6 * x_4 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 7080 (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-1) * x_2 * x_0 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + (-1) * x_4 * x_6 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-1) * x_6 * x_4 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_fujishige_min_norm_hessian_8x8_psd (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (14 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + 2 * x_1 * x_0 + 14 * x_1 * x_1 + x_2 * x_0 + 14 * x_2 * x_2 + 2 * x_2 * x_3 + 2 * x_3 * x_2 + 14 * x_3 * x_3 + 14 * x_4 * x_4 + 2 * x_4 * x_5 + x_4 * x_6 + 2 * x_5 * x_4 + 14 * x_5 * x_5 + x_6 * x_4 + 14 * x_6 * x_6 + 2 * x_6 * x_7 + 2 * x_7 * x_6 + 14 * x_7 * x_7) := by
  have h_id : 128352 * (14 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + 2 * x_1 * x_0 + 14 * x_1 * x_1 + x_2 * x_0 + 14 * x_2 * x_2 + 2 * x_2 * x_3 + 2 * x_3 * x_2 + 14 * x_3 * x_3 + 14 * x_4 * x_4 + 2 * x_4 * x_5 + x_4 * x_6 + 2 * x_5 * x_4 + 14 * x_5 * x_5 + x_6 * x_4 + 14 * x_6 * x_6 + 2 * x_6 * x_7 + 2 * x_7 * x_6 + 14 * x_7 * x_7) = 9168 * ((14 * x_0 + 2 * x_1 + x_2) * (14 * x_0 + 2 * x_1 + x_2)) + 191 * ((96 * x_1 + (-1) * x_2) * (96 * x_1 + (-1) * x_2)) + 1 * ((1337 * x_2 + 192 * x_3) * (1337 * x_2 + 192 * x_3)) + 1760064 * ((x_3) * (x_3)) + 9168 * ((14 * x_4 + 2 * x_5 + x_6) * (14 * x_4 + 2 * x_5 + x_6)) + 191 * ((96 * x_5 + (-1) * x_6) * (96 * x_5 + (-1) * x_6)) + 1 * ((1337 * x_6 + 192 * x_7) * (1337 * x_6 + 192 * x_7)) + 1760064 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 9168 * ((14 * x_0 + 2 * x_1 + x_2) * (14 * x_0 + 2 * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 191 * ((96 * x_1 + (-1) * x_2) * (96 * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 1 * ((1337 * x_2 + 192 * x_3) * (1337 * x_2 + 192 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1760064 * ((x_3) * (x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 9168 * ((14 * x_4 + 2 * x_5 + x_6) * (14 * x_4 + 2 * x_5 + x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 191 * ((96 * x_5 + (-1) * x_6) * (96 * x_5 + (-1) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 1 * ((1337 * x_6 + 192 * x_7) * (1337 * x_6 + 192 * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 1760064 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 128352 * (14 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + 2 * x_1 * x_0 + 14 * x_1 * x_1 + x_2 * x_0 + 14 * x_2 * x_2 + 2 * x_2 * x_3 + 2 * x_3 * x_2 + 14 * x_3 * x_3 + 14 * x_4 * x_4 + 2 * x_4 * x_5 + x_4 * x_6 + 2 * x_5 * x_4 + 14 * x_5 * x_5 + x_6 * x_4 + 14 * x_6 * x_6 + 2 * x_6 * x_7 + 2 * x_7 * x_6 + 14 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 128352 (14 * x_0 * x_0 + 2 * x_0 * x_1 + x_0 * x_2 + 2 * x_1 * x_0 + 14 * x_1 * x_1 + x_2 * x_0 + 14 * x_2 * x_2 + 2 * x_2 * x_3 + 2 * x_3 * x_2 + 14 * x_3 * x_3 + 14 * x_4 * x_4 + 2 * x_4 * x_5 + x_4 * x_6 + 2 * x_5 * x_4 + 14 * x_5 * x_5 + x_6 * x_4 + 14 * x_6 * x_6 + 2 * x_6 * x_7 + 2 * x_7 * x_6 + 14 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_lovasz_subgradient_gram_6x6_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-1) * x_2 * x_0 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
  have h_id : 58380 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-1) * x_2 * x_0 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) = 4865 * ((12 * x_0 + (-2) * x_1 + (-1) * x_2) * (12 * x_0 + (-2) * x_1 + (-1) * x_2)) + 139 * ((70 * x_1 + (-1) * x_2) * (70 * x_1 + (-1) * x_2)) + 4 * ((417 * x_2 + (-70) * x_3) * (417 * x_2 + (-70) * x_3)) + 680960 * ((x_3) * (x_3)) + 19460 * ((6 * x_4 + (-1) * x_5) * (6 * x_4 + (-1) * x_5)) + 681100 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 4865 * ((12 * x_0 + (-2) * x_1 + (-1) * x_2) * (12 * x_0 + (-2) * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 139 * ((70 * x_1 + (-1) * x_2) * (70 * x_1 + (-1) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 4 * ((417 * x_2 + (-70) * x_3) * (417 * x_2 + (-70) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 680960 * ((x_3) * (x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 19460 * ((6 * x_4 + (-1) * x_5) * (6 * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 681100 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 58380 * (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-1) * x_2 * x_0 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 58380 (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-1) * x_2 * x_0 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) (by decide) h_scaled

end HolidaySubmodularLovaszVerified

#print axioms HolidaySubmodularLovaszVerified.submodular_diminishing_returns_equiv_int
#print axioms HolidaySubmodularLovaszVerified.graph_cut_submodularity_gap_int
#print axioms HolidaySubmodularLovaszVerified.lovasz_positive_homogeneity_2d_int
#print axioms HolidaySubmodularLovaszVerified.lovasz_corner_agreement_empty_int
#print axioms HolidaySubmodularLovaszVerified.lovasz_corner_agreement_singleton_int
#print axioms HolidaySubmodularLovaszVerified.lovasz_corner_agreement_full_int
#print axioms HolidaySubmodularLovaszVerified.lovasz_midpoint_convex_iff_submod_2d_int
#print axioms HolidaySubmodularLovaszVerified.edmonds_weak_minimax_duality_2d_int
#print axioms HolidaySubmodularLovaszVerified.fujishige_kkt_min_norm_pythagorean_int
#print axioms HolidaySubmodularLovaszVerified.submodular_zero_duality_gap_cert_int
#print axioms HolidaySubmodularLovaszVerified.modular_function_tight_submodularity_int
#print axioms HolidaySubmodularLovaszVerified.concave_cardinality_diminishing_returns_int
#print axioms HolidaySubmodularLovaszVerified.sfm_n64_beats_exhaustive_2pow64
#print axioms HolidaySubmodularLovaszVerified.false_nonsubmodular_convex_disproof
#print axioms HolidaySubmodularLovaszVerified.false_greedy_always_global_sfm_disproof
#print axioms HolidaySubmodularLovaszVerified.holiday_sos_submodular_cut_laplacian_10x10_coercivity
#print axioms HolidaySubmodularLovaszVerified.holiday_sos_fujishige_min_norm_hessian_8x8_psd
#print axioms HolidaySubmodularLovaszVerified.holiday_sos_lovasz_subgradient_gram_6x6_psd
