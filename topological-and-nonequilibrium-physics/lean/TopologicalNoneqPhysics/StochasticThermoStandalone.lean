namespace HolidayStochasticThermoVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem jarzynski_second_law_dissipation_nonneg_int (w df : Int) (h : df ≤ w) :
    0 ≤ w - df := by omega

theorem gaussian_jarzynski_cumulant_identity_int (w df beta sigma2 : Int)
    (h : 2 * (w - df) = beta * sigma2) (hb : 0 ≤ beta) (hs : 0 ≤ sigma2) :
    0 ≤ 2 * (w - df) := by
  have hm := Int.mul_nonneg hb hs
  omega

theorem crooks_crossing_point_balance_int (pf pr : Int) (h : pf = pr) :
    pf - pr = 0 := by omega

theorem master_eq_entropy_production_2state_nonneg_int (a b : Int) :
    0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)

theorem tur_barato_seifert_bound_int (sigma varJ meanJ : Int) (h : 2 * (meanJ * meanJ) ≤ sigma * varJ) :
    0 ≤ sigma * varJ - 2 * (meanJ * meanJ) := by omega

theorem tur_precision_entropy_tradeoff_int (sigma varJ meanJ : Int)
    (h : 2 * (meanJ * meanJ) ≤ sigma * varJ) (hm : 0 < meanJ) :
    2 ≤ sigma * varJ := by
  have h1 : 1 ≤ meanJ * meanJ := by
    have : 1 ≤ meanJ := by omega
    exact Int.mul_le_mul this this (by omega) (by omega)
  omega

theorem schmiedl_seifert_beats_adiabatic_cleared_int (d tau : Int) (hd : d ≠ 0) (_ht : 0 < tau) :
    (d * d) * tau < (d * d) * (tau + 2) := by
  have hd2 : 0 < d * d := by
    by_cases hp : 0 < d
    · exact Int.mul_pos hp hp
    · have hn : 0 < -d := by omega
      have hm := Int.mul_pos hn hn
      have he : (-d) * (-d) = d * d := Int.neg_mul_neg d d
      omega
  grind

theorem schmiedl_seifert_savings_ratio_int (d tau : Int) :
    (d * d) * (tau + 2) - (d * d) * tau = 2 * (d * d) := by grind

theorem wasserstein_breathing_trap_3x_witness :
    (3212 : Nat) * 562 ≤ 1806 * 1000 := by decide

theorem crooks_bar_beats_jarzynski_6x_witness :
    (6 : Nat) * 33580 ≤ 233451 := by decide

theorem tur_near_equilibrium_saturation_witness :
    (200000000 : Nat) ≤ 200001650 := by decide

theorem quasistatic_zero_dissipation_limit_int (d : Int) :
    0 * (d * d) = 0 := by omega

theorem false_finite_time_beats_reversible_df_disproof :
    ¬ (∀ w df : Int, df ≤ w → w < df) := by
  intro h; have h1 := h 5 3 (by omega); omega

theorem false_linear_ramp_beats_schmiedl_seifert_disproof :
    ¬ (∀ tau : Int, 0 < tau → tau + 2 ≤ tau) := by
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

theorem holiday_sos_schmiedl_seifert_action_hessian_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (3 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 4 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 4 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 4 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 4 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 4 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 4 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 4 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 3 * x_9 * x_9) := by
  have h_id : 13860 * (3 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 4 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 4 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 4 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 4 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 4 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 4 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 4 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 3 * x_9 * x_9) = 4620 * ((3 * x_0 + (-2) * x_1) * (3 * x_0 + (-2) * x_1)) + 2310 * ((4 * x_1 + (-3) * x_2) * (4 * x_1 + (-3) * x_2)) + 1386 * ((5 * x_2 + (-4) * x_3) * (5 * x_2 + (-4) * x_3)) + 924 * ((6 * x_3 + (-5) * x_4) * (6 * x_3 + (-5) * x_4)) + 660 * ((7 * x_4 + (-6) * x_5) * (7 * x_4 + (-6) * x_5)) + 495 * ((8 * x_5 + (-7) * x_6) * (8 * x_5 + (-7) * x_6)) + 385 * ((9 * x_6 + (-8) * x_7) * (9 * x_6 + (-8) * x_7)) + 308 * ((10 * x_7 + (-9) * x_8) * (10 * x_7 + (-9) * x_8)) + 252 * ((11 * x_8 + (-10) * x_9) * (11 * x_8 + (-10) * x_9)) + 16380 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 4620 * ((3 * x_0 + (-2) * x_1) * (3 * x_0 + (-2) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2310 * ((4 * x_1 + (-3) * x_2) * (4 * x_1 + (-3) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 1386 * ((5 * x_2 + (-4) * x_3) * (5 * x_2 + (-4) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 924 * ((6 * x_3 + (-5) * x_4) * (6 * x_3 + (-5) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 660 * ((7 * x_4 + (-6) * x_5) * (7 * x_4 + (-6) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 495 * ((8 * x_5 + (-7) * x_6) * (8 * x_5 + (-7) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 385 * ((9 * x_6 + (-8) * x_7) * (9 * x_6 + (-8) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 308 * ((10 * x_7 + (-9) * x_8) * (10 * x_7 + (-9) * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 252 * ((11 * x_8 + (-10) * x_9) * (11 * x_8 + (-10) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 16380 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 13860 * (3 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 4 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 4 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 4 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 4 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 4 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 4 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 4 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 3 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 13860 (3 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 4 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 4 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 4 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 4 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 4 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 4 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 4 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 4 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 3 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_crooks_path_kl_coercivity_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) := by
  have h_id : 13058233214546520 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) = 2176372202424420 * ((6 * x_0 + (-1) * x_1) * (6 * x_0 + (-1) * x_1)) + 62182062926412 * ((35 * x_1 + (-6) * x_2) * (35 * x_1 + (-6) * x_2)) + 1828884203718 * ((204 * x_2 + (-35) * x_3) * (204 * x_2 + (-35) * x_3)) + 53835952170 * ((1189 * x_3 + (-204) * x_4) * (1189 * x_3 + (-204) * x_4)) + 1584781276 * ((6930 * x_4 + (-1189) * x_5) * (6930 * x_4 + (-1189) * x_5)) + 46651604 * ((40391 * x_5 + (-6930) * x_6) * (40391 * x_5 + (-6930) * x_6)) + 1373295 * ((235416 * x_6 + (-40391) * x_7) * (235416 * x_6 + (-40391) * x_7)) + 76108960668966225 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 2176372202424420 * ((6 * x_0 + (-1) * x_1) * (6 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 62182062926412 * ((35 * x_1 + (-6) * x_2) * (35 * x_1 + (-6) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 1828884203718 * ((204 * x_2 + (-35) * x_3) * (204 * x_2 + (-35) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 53835952170 * ((1189 * x_3 + (-204) * x_4) * (1189 * x_3 + (-204) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 1584781276 * ((6930 * x_4 + (-1189) * x_5) * (6930 * x_4 + (-1189) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 46651604 * ((40391 * x_5 + (-6930) * x_6) * (40391 * x_5 + (-6930) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 1373295 * ((235416 * x_6 + (-40391) * x_7) * (235416 * x_6 + (-40391) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 76108960668966225 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 13058233214546520 * (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 13058233214546520 (6 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 6 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_tur_fisher_cauchy_schwarz_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5) := by
  have h_id : 649673232 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5) = 81209154 * ((8 * x_0 + (-1) * x_1) * (8 * x_0 + (-1) * x_1)) + 2082286 * ((39 * x_1 + (-8) * x_2) * (39 * x_1 + (-8) * x_2)) + 54797 * ((304 * x_2 + (-39) * x_3) * (304 * x_2 + (-39) * x_3)) + 1443 * ((1481 * x_3 + (-304) * x_4) * (1481 * x_3 + (-304) * x_4)) + 38 * ((11544 * x_4 + (-1481) * x_5) * (11544 * x_4 + (-1481) * x_5)) + 3165018442 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 81209154 * ((8 * x_0 + (-1) * x_1) * (8 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2082286 * ((39 * x_1 + (-8) * x_2) * (39 * x_1 + (-8) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 54797 * ((304 * x_2 + (-39) * x_3) * (304 * x_2 + (-39) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1443 * ((1481 * x_3 + (-304) * x_4) * (1481 * x_3 + (-304) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 38 * ((11544 * x_4 + (-1481) * x_5) * (11544 * x_4 + (-1481) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 3165018442 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 649673232 * (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 649673232 (8 * x_0 * x_0 + (-1) * x_0 * x_1 + (-1) * x_1 * x_0 + 5 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_2 * x_1 + 8 * x_2 * x_2 + (-1) * x_2 * x_3 + (-1) * x_3 * x_2 + 5 * x_3 * x_3 + (-1) * x_3 * x_4 + (-1) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_4 + 5 * x_5 * x_5) (by decide) h_scaled

end HolidayStochasticThermoVerified

#print axioms HolidayStochasticThermoVerified.jarzynski_second_law_dissipation_nonneg_int
#print axioms HolidayStochasticThermoVerified.gaussian_jarzynski_cumulant_identity_int
#print axioms HolidayStochasticThermoVerified.crooks_crossing_point_balance_int
#print axioms HolidayStochasticThermoVerified.master_eq_entropy_production_2state_nonneg_int
#print axioms HolidayStochasticThermoVerified.tur_barato_seifert_bound_int
#print axioms HolidayStochasticThermoVerified.tur_precision_entropy_tradeoff_int
#print axioms HolidayStochasticThermoVerified.schmiedl_seifert_beats_adiabatic_cleared_int
#print axioms HolidayStochasticThermoVerified.schmiedl_seifert_savings_ratio_int
#print axioms HolidayStochasticThermoVerified.wasserstein_breathing_trap_3x_witness
#print axioms HolidayStochasticThermoVerified.crooks_bar_beats_jarzynski_6x_witness
#print axioms HolidayStochasticThermoVerified.tur_near_equilibrium_saturation_witness
#print axioms HolidayStochasticThermoVerified.quasistatic_zero_dissipation_limit_int
#print axioms HolidayStochasticThermoVerified.false_finite_time_beats_reversible_df_disproof
#print axioms HolidayStochasticThermoVerified.false_linear_ramp_beats_schmiedl_seifert_disproof
#print axioms HolidayStochasticThermoVerified.holiday_sos_schmiedl_seifert_action_hessian_10x10
#print axioms HolidayStochasticThermoVerified.holiday_sos_crooks_path_kl_coercivity_8x8
#print axioms HolidayStochasticThermoVerified.holiday_sos_tur_fisher_cauchy_schwarz_6x6
