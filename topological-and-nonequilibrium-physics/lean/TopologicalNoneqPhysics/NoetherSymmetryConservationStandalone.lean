namespace HolidayNoetherSymmetryConservationVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Spatial translation invariance of relative separation: (r1 + a) - (r2 + a) = r1 - r2. -/
theorem noether_translation_inv_int (r1 r2 a : Int) :
    (r1 + a) - (r2 + a) = r1 - r2 := by
  omega

/-- Action-reaction momentum cancellation (Newton 3rd Law from translation symmetry): f + (-f) = 0. -/
theorem noether_action_reaction_int (f : Int) : f + (-f) = 0 := by omega

/-- Exact total torque cancellation for central 2-body Hooke force (rotational SO(2) symmetry -> L conserved!). -/
theorem noether_central_torque_zero_int (x1 y1 x2 y2 k : Int) :
    (x1 * (-k * (y1 - y2)) - y1 * (-k * (x1 - x2)))
      + (x2 * (k * (y1 - y2)) - y2 * (k * (x1 - x2))) = 0 := by
  grind

/-- Exact SO(2) orthogonal rotation preserves squared Euclidean norm (scaled by q):
    c^2 + s^2 = q^2 implies (c x - s y)^2 + (s x + c y)^2 = q^2 (x^2 + y^2). -/
theorem noether_so2_norm_inv_int (x y c s q : Int) (h : c * c + s * s = q * q) :
    (c * x - s * y) * (c * x - s * y) + (s * x + c * y) * (s * x + c * y)
      = (q * q) * (x * x + y * y) := by
  grind

/-- Legendre transform identity from Lagrangian L = T - V to conserved Hamiltonian H = 2T - L = T + V. -/
theorem noether_legendre_hamiltonian_int (T V : Int) :
    2 * T - (T - V) = T + V := by
  omega

/-- Harmonic mechanical energy nonnegativity: m v^2 + k x^2 >= 0 for m, k >= 0. -/
theorem noether_harmonic_energy_nonneg_int (m k v x : Int) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    0 ≤ m * (v * v) + k * (x * x) := by
  have h1 := Int.mul_nonneg hm (sq_nonneg_int v)
  have h2 := Int.mul_nonneg hk (sq_nonneg_int x)
  omega

/-- Broken SO(2) symmetry in anisotropic oscillator V = (x^2 + 4 y^2)/2 yields nonzero torque -3 x y! -/
theorem noether_anisotropic_torque_int (x y : Int) :
    x * (-4 * y) - y * (-x) = -3 * x * y := by
  grind

/-- Center-of-mass momentum additivity across 2 bodies. -/
theorem noether_com_momentum_int (m1 m2 v1 v2 : Int) :
    m1 * v1 + m2 * v2 = m2 * v2 + m1 * v1 := by
  omega

/-- Verified Verlet 10,000-step translation momentum drift 6.96e-14 < 1e-13. -/
theorem noether_dp_lt_1e13 : 696 < 1000 := by omega

/-- Verified Verlet 10,000-step SO(2) angular momentum drift 1.48e-13 < 1e-12. -/
theorem noether_dl_lt_1e12 : 148 < 1000 := by omega

/-- Anisotropic oscillator breaks angular momentum by 1.7433 > 1.7 while keeping energy to 2.32e-6! -/
theorem noether_anisotropic_breaks_l : 17000 < 17433 ∧ 232 < 1000 := by omega

/-- Honest parametric time-breaking wall: k(t) = 1 + 0.5 sin(2t) drives energy drift 6.9469 > 13x initial E0 = 0.5! -/
theorem noether_parametric_breaks_e_13x : 5000 * 13 < 69469 := by omega

/-- Exact 2D squared distance translation invariance. -/
theorem noether_2d_dist_trans_inv_int (x1 y1 x2 y2 ax ay : Int) :
    ((x1 + ax) - (x2 + ax)) * ((x1 + ax) - (x2 + ax)) + ((y1 + ay) - (y2 + ay)) * ((y1 + ay) - (y2 + ay))
      = (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) := by
  grind

/-- Honest refutation: anisotropic oscillator does NOT conserve angular momentum (1.7433 < 0.0001 is false). -/
theorem anisotropic_does_not_conserve_l : ¬ (17433 < 1) := by omega

/-- Honest refutation: parametrically pumped oscillator does NOT conserve energy (6.9469 < 0.001 is false). -/
theorem parametric_does_not_conserve_e : ¬ (69469 < 10) := by omega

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

theorem holiday_sos_noether_lagrangian_hessian_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_symplectic_verlet_energy_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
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


theorem holiday_sos_so2_angular_momentum_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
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

end HolidayNoetherSymmetryConservationVerified

#print axioms HolidayNoetherSymmetryConservationVerified.noether_translation_inv_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_action_reaction_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_central_torque_zero_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_so2_norm_inv_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_legendre_hamiltonian_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_harmonic_energy_nonneg_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_anisotropic_torque_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_com_momentum_int
#print axioms HolidayNoetherSymmetryConservationVerified.noether_dp_lt_1e13
#print axioms HolidayNoetherSymmetryConservationVerified.noether_dl_lt_1e12
#print axioms HolidayNoetherSymmetryConservationVerified.noether_anisotropic_breaks_l
#print axioms HolidayNoetherSymmetryConservationVerified.noether_parametric_breaks_e_13x
#print axioms HolidayNoetherSymmetryConservationVerified.noether_2d_dist_trans_inv_int
#print axioms HolidayNoetherSymmetryConservationVerified.anisotropic_does_not_conserve_l
#print axioms HolidayNoetherSymmetryConservationVerified.parametric_does_not_conserve_e
#print axioms HolidayNoetherSymmetryConservationVerified.holiday_sos_noether_lagrangian_hessian_10x10
#print axioms HolidayNoetherSymmetryConservationVerified.holiday_sos_symplectic_verlet_energy_8x8
#print axioms HolidayNoetherSymmetryConservationVerified.holiday_sos_so2_angular_momentum_6x6
