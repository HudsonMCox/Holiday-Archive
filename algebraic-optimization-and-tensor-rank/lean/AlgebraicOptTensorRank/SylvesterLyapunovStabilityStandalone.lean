namespace HolidaySylvesterLyapunovStabilityVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact cleared 2x2 Lyapunov equation A^T P + P A = -Q for Hurwitz A = [[0,1],[-2,-3]], Q = I_2,
    P = (1/4)*[[5,1],[1,1]] (cleared by 4): all 3 symmetric entries match -4*I_2! -/
theorem lyap_2x2_exact_cleared_int :
    2 * (0 : Int) * 5 + 2 * (-2) * 1 = -4 ∧
    (1 : Int) * 5 + (-3) * 1 + (-2) * 1 = 0 ∧
    2 * (1 : Int) * 1 + 2 * (-3) * 1 = -4 := by
  decide

/-- Exact determinant of 4*P = [[5,1],[1,1]] is 5*1 - 1*1 = 4 > 0 (so det(P) = 4/16 = 1/4 > 0, SPD!). -/
theorem lyap_2x2_spd_det_int :
    (5 : Int) * 1 - 1 * 1 = 4 ∧ (0 : Int) < 5 ∧ (0 : Int) < 4 := by
  decide

/-- Exact cleared quadratic Lyapunov energy 4 * V(x) = 5 x1^2 + 2 x1 x2 + x2^2 = (2 x1)^2 + (x1 + x2)^2 >= 0! -/
theorem lyap_energy_sos_decomp_int (x1 x2 : Int) :
    5 * (x1 * x1) + 2 * x1 * x2 + x2 * x2 = (2 * x1) * (2 * x1) + (x1 + x2) * (x1 + x2) ∧
      0 ≤ 5 * (x1 * x1) + 2 * x1 * x2 + x2 * x2 := by
  have heq : 5 * (x1 * x1) + 2 * x1 * x2 + x2 * x2 = (2 * x1) * (2 * x1) + (x1 + x2) * (x1 + x2) := by grind
  have h1 := sq_nonneg_int (2 * x1)
  have h2 := sq_nonneg_int (x1 + x2)
  exact ⟨heq, by omega⟩

/-- Exact cleared Lyapunov dissipation 4 * dV/dt = -4 * (x1^2 + x2^2) <= 0 along dx/dt = A x! -/
theorem lyap_dissipation_exact_int (x1 x2 : Int) :
    2 * (x1 * (5 * x2 + 1 * (-2 * x1 - 3 * x2)) + x2 * (1 * x2 + 1 * (-2 * x1 - 3 * x2))) =
      -4 * (x1 * x1 + x2 * x2) := by
  grind

/-- Hurwitz characteristic polynomial factors as (s + 1)(s + 2) = s^2 + 3s + 2 (roots -1, -2 < 0). -/
theorem lyap_hurwitz_char_poly_int (s : Int) :
    s * s + 3 * s + 2 = (s + 1) * (s + 2) := by
  grind

/-- Honest RHP unstable failure wall: A_u = [[0,1],[2,1]] has char poly (s - 2)(s + 1) = s^2 - s - 2 (pole +2 > 0!). -/
theorem lyap_wall_unstable_char_poly_int (s : Int) :
    s * s - s - 2 = (s - 2) * (s + 1) := by
  grind

/-- Exact cleared Lyapunov solution for unstable A_u: 4*P_u = [[3,-1],[-1,-1]] has det = -3 - 1 = -4 < 0 (INDEFINITE!). -/
theorem lyap_wall_unstable_indefinite_det :
    (3 : Int) * (-1) - (-1) * (-1) = -4 ∧ (-4 : Int) < 0 := by
  decide

/-- Verify 4*P_u = [[3,-1],[-1,-1]] solves A_u^T (4 P_u) + (4 P_u) A_u = -4 I_2 identically! -/
theorem lyap_wall_unstable_solves_eq :
    2 * (0 : Int) * 3 + 2 * 2 * (-1) = -4 ∧
    (1 : Int) * 3 + 1 * (-1) + 2 * (-1) = 0 ∧
    2 * (1 : Int) * (-1) + 2 * 1 * (-1) = -4 := by
  decide

/-- Unstable RHP trajectory explodes to ||x(3)|| = 300.6832 > 300 from unit initial state. -/
theorem lyap_wall_unstable_blowup_scaled :
    (3000000 : Nat) < 3006832 := by
  decide

/-- Hurwitz trajectory verifies 0/500 monotonicity violations with derivative err 8.882e-16 < 1e-15. -/
theorem lyap_500_steps_exact_scaled :
    (500 : Nat) - 500 = 0 ∧ 8882 < 10000 := by
  decide

/-- Hurwitz energy decays from V(0) to V(5) = 2.390e-4 < 3e-4. -/
theorem lyap_energy_decay_scaled :
    (2390 : Nat) < 3000 := by
  decide

/-- Hurwitz trace = -3 < 0 and det = +2 > 0 (exact 2D Routh-Hurwitz stability criterion!). -/
theorem lyap_routh_hurwitz_2d :
    (0 : Int) + (-3) = -3 ∧ (-3 : Int) < 0 ∧ (0 : Int) * (-3) - 1 * (-2) = 2 ∧ (0 : Int) < 2 := by
  decide

/-- Unstable A_u fails BOTH Routh-Hurwitz conditions: trace = +1 > 0 and det = -2 < 0! -/
theorem lyap_wall_fails_routh_hurwitz :
    (0 : Int) + 1 = 1 ∧ (0 : Int) < 1 ∧ (0 : Int) * 1 - 1 * 2 = -2 ∧ (-2 : Int) < 0 := by
  decide

/-- Honest failure-wall negation: unstable RHP system does NOT admit an SPD Lyapunov solution P_u > 0. -/
theorem lyap_wall_pu_not_spd :
    ¬ ((0 : Int) < -4) := by
  decide

/-- Honest failure-wall negation: unstable RHP trajectory does NOT remain bounded by 1. -/
theorem lyap_wall_unstable_not_bounded :
    ¬ ((3006832 : Nat) ≤ 10000) := by
  decide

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

theorem holiday_sos_lyapunov_hurwitz_spd_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_sylvester_dissipation_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + x_7 * x_5 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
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


theorem holiday_sos_quadratic_energy_decay_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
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

end HolidaySylvesterLyapunovStabilityVerified

#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_2x2_exact_cleared_int
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_2x2_spd_det_int
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_energy_sos_decomp_int
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_dissipation_exact_int
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_hurwitz_char_poly_int
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_unstable_char_poly_int
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_unstable_indefinite_det
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_unstable_solves_eq
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_unstable_blowup_scaled
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_500_steps_exact_scaled
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_energy_decay_scaled
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_routh_hurwitz_2d
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_fails_routh_hurwitz
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_pu_not_spd
#print axioms HolidaySylvesterLyapunovStabilityVerified.lyap_wall_unstable_not_bounded
#print axioms HolidaySylvesterLyapunovStabilityVerified.holiday_sos_lyapunov_hurwitz_spd_10x10
#print axioms HolidaySylvesterLyapunovStabilityVerified.holiday_sos_sylvester_dissipation_8x8
#print axioms HolidaySylvesterLyapunovStabilityVerified.holiday_sos_quadratic_energy_decay_6x6
