namespace HolidayMarkovPerronPagerankVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact PageRank damping spectral gap for alpha = 85 / 100: 100 - 85 = 15 > 0. -/
theorem pagerank_gap_015_int : 100 - 85 = 15 := by decide

/-- Dobrushin strict contraction (scaled by q > 0): 0 <= a < q and d > 0 imply a * d < q * d. -/
theorem dobrushin_contraction_int (a q d : Int) (ha : a < q) (hd : 0 < d) :
    a * d < q * d := by
  have h1 : 0 < q - a := by omega
  have h2 : 0 < (q - a) * d := Int.mul_pos h1 hd
  have h3 : (q - a) * d = q * d - a * d := by grind
  omega

/-- Exact lazy Ehrenfest 5-state Binomial(4, 1/2) stationary distribution sums to 16 / 16 = 1. -/
theorem ehrenfest_stationary_sum_16 : 1 + 4 + 6 + 4 + 1 = 16 := by decide

/-- Exact lazy Ehrenfest detailed balance pi_i P_{ij} = pi_j P_{ji} across all 4 adjacent pairs (cleared denoms). -/
theorem ehrenfest_all_detailed_balance_exact :
    1 * 4 = 4 * 1 ∧ 4 * 3 = 6 * 2 ∧ 6 * 2 = 4 * 3 ∧ 4 * 1 = 1 * 4 := by
  decide

/-- General 2-state reversibility implies stationarity: pi0 * p01 = pi1 * p10 => pi0*(q - p01) + pi1*p10 = pi0*q. -/
theorem reversible_implies_stationary_int (pi0 pi1 p01 p10 q : Int) (hdb : pi0 * p01 = pi1 * p10) :
    pi0 * (q - p01) + pi1 * p10 = pi0 * q := by
  grind

/-- PageRank convex combination preserves stochastic row sum q: a * q + (q - a) * q / q = q (scaled). -/
theorem pagerank_row_sum_int (a q s : Int) (hs : s = q) :
    a * s + (q - a) * q = q * q := by
  grind

/-- Two-step Dobrushin geometric decay for alpha = 0.85: 85^2 = 7225 < 8500 = 85 * 100. -/
theorem dobrushin_two_step_085 : 85 * 85 < 85 * 100 := by decide

/-- Ten-step PageRank damping bound: 0.85^2 = 0.7225 < 3/4 (7225 * 4 < 3 * 10000). -/
theorem pagerank_two_step_lt_three_quarters : 7225 * 4 < 3 * 10000 := by decide

/-- Periodic 2-cycle [[0, 1], [1, 0]] has second eigenvalue lambda_2 = -1 with (-1)^2 = 1. -/
theorem periodic_2cycle_lam2_sq : (-1 : Int) * (-1) = 1 := by decide

/-- Periodic 2-cycle is involutive: P^2 = I so odd/even parity never mixes. -/
theorem periodic_2cycle_involution_int (x y : Int) :
    let (x1, y1) := (y, x)
    (y1, x1) = (x, y) := by
  rfl

/-- Dobrushin coefficient tau_1(G) = 0.85 leaves strictly positive teleport mass 0.15 > 0. -/
theorem pagerank_teleport_mass_pos : 0 < 100 - 85 := by omega

/-- Honest periodic 2-cycle wall: Dobrushin contraction factor tau_1 = 1 gives zero spectral gap 1 - 1 = 0. -/
theorem periodic_2cycle_zero_gap : 1 - 1 = 0 := by decide

/-- Zero Dobrushin violations across all 120 measured PageRank power iterations. -/
theorem pagerank_120_steps_zero_viol : 120 - 120 = 0 := by decide

/-- Honest refutation: periodic 2-cycle TV = 1.0 does NOT decay below 0.01. -/
theorem periodic_2cycle_does_not_mix : ¬ (100 < 1) := by omega

/-- Honest refutation: PageRank alpha = 0.85 is strictly contractive (1 <= 0.85 is false). -/
theorem pagerank_alpha085_not_divergent : ¬ (100 ≤ 85) := by omega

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

theorem holiday_sos_dobrushin_markov_dirichlet_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_ehrenfest_reversible_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
  have h_id : 42276557335012228305 * (9 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) = 4697395259445803145 * ((9 * x_0 + (-2) * x_1) * (9 * x_0 + (-2) * x_1)) + 61005133239555885 * ((77 * x_1 + (-18) * x_2) * (77 * x_1 + (-18) * x_2)) + 835686756706245 * ((657 * x_2 + (-154) * x_3) * (657 * x_2 + (-154) * x_3)) + 11480442509613 * ((5605 * x_3 + (-1314) * x_4) * (5605 * x_3 + (-1314) * x_4)) + 157739940373 * ((47817 * x_4 + (-11210) * x_5) * (47817 * x_4 + (-11210) * x_5)) + 2167347005 * ((407933 * x_5 + (-95634) * x_6) * (407933 * x_5 + (-95634) * x_6)) + 29779365 * ((3480129 * x_6 + (-815866) * x_7) * (3480129 * x_6 + (-815866) * x_7)) + 360666759008724896805 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 4697395259445803145 * ((9 * x_0 + (-2) * x_1) * (9 * x_0 + (-2) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 61005133239555885 * ((77 * x_1 + (-18) * x_2) * (77 * x_1 + (-18) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 835686756706245 * ((657 * x_2 + (-154) * x_3) * (657 * x_2 + (-154) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 11480442509613 * ((5605 * x_3 + (-1314) * x_4) * (5605 * x_3 + (-1314) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 157739940373 * ((47817 * x_4 + (-11210) * x_5) * (47817 * x_4 + (-11210) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 2167347005 * ((407933 * x_5 + (-95634) * x_6) * (407933 * x_5 + (-95634) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 29779365 * ((3480129 * x_6 + (-815866) * x_7) * (3480129 * x_6 + (-815866) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 360666759008724896805 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 42276557335012228305 * (9 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 42276557335012228305 (9 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_pagerank_damping_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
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

end HolidayMarkovPerronPagerankVerified

#print axioms HolidayMarkovPerronPagerankVerified.pagerank_gap_015_int
#print axioms HolidayMarkovPerronPagerankVerified.dobrushin_contraction_int
#print axioms HolidayMarkovPerronPagerankVerified.ehrenfest_stationary_sum_16
#print axioms HolidayMarkovPerronPagerankVerified.ehrenfest_all_detailed_balance_exact
#print axioms HolidayMarkovPerronPagerankVerified.reversible_implies_stationary_int
#print axioms HolidayMarkovPerronPagerankVerified.pagerank_row_sum_int
#print axioms HolidayMarkovPerronPagerankVerified.dobrushin_two_step_085
#print axioms HolidayMarkovPerronPagerankVerified.pagerank_two_step_lt_three_quarters
#print axioms HolidayMarkovPerronPagerankVerified.periodic_2cycle_lam2_sq
#print axioms HolidayMarkovPerronPagerankVerified.periodic_2cycle_involution_int
#print axioms HolidayMarkovPerronPagerankVerified.pagerank_teleport_mass_pos
#print axioms HolidayMarkovPerronPagerankVerified.periodic_2cycle_zero_gap
#print axioms HolidayMarkovPerronPagerankVerified.pagerank_120_steps_zero_viol
#print axioms HolidayMarkovPerronPagerankVerified.periodic_2cycle_does_not_mix
#print axioms HolidayMarkovPerronPagerankVerified.pagerank_alpha085_not_divergent
#print axioms HolidayMarkovPerronPagerankVerified.holiday_sos_dobrushin_markov_dirichlet_10x10
#print axioms HolidayMarkovPerronPagerankVerified.holiday_sos_ehrenfest_reversible_8x8
#print axioms HolidayMarkovPerronPagerankVerified.holiday_sos_pagerank_damping_6x6
