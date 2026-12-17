namespace HolidayLiePoissonNambuVerified

private theorem lp_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have he : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem so3_lie_poisson_jacobi_int (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) :
    let cx1 := fun (_u1 u2 u3 _v1 v2 v3 : Int) => u2 * v3 - u3 * v2
    let cx2 := fun (u1 _u2 u3 v1 _v2 v3 : Int) => u3 * v1 - u1 * v3
    let cx3 := fun (u1 u2 _u3 v1 v2 _v3 : Int) => u1 * v2 - u2 * v1
    (cx1 a1 a2 a3 (cx1 b1 b2 b3 c1 c2 c3) (cx2 b1 b2 b3 c1 c2 c3) (cx3 b1 b2 b3 c1 c2 c3) +
     cx1 b1 b2 b3 (cx1 c1 c2 c3 a1 a2 a3) (cx2 c1 c2 c3 a1 a2 a3) (cx3 c1 c2 c3 a1 a2 a3) +
     cx1 c1 c2 c3 (cx1 a1 a2 a3 b1 b2 b3) (cx2 a1 a2 a3 b1 b2 b3) (cx3 a1 a2 a3 b1 b2 b3) = 0) := by
  grind

theorem nambu_3bracket_antisym_12_int (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) :
    let det3 := fun (u1 u2 u3 v1 v2 v3 w1 w2 w3 : Int) =>
      u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) + u3 * (v1 * w2 - v2 * w1)
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 + det3 b1 b2 b3 a1 a2 a3 c1 c2 c3 = 0 := by grind

theorem nambu_3bracket_antisym_23_int (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) :
    let det3 := fun (u1 u2 u3 v1 v2 v3 w1 w2 w3 : Int) =>
      u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) + u3 * (v1 * w2 - v2 * w1)
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 + det3 a1 a2 a3 c1 c2 c3 b1 b2 b3 = 0 := by grind

theorem nambu_hamiltonian_conservation_int (h1 h2 h3 c1 c2 c3 : Int) :
    h1 * (h2 * c3 - h3 * c2) + h2 * (h3 * c1 - h1 * c3) + h3 * (h1 * c2 - h2 * c1) = 0 := by grind

theorem nambu_casimir_conservation_int (h1 h2 h3 c1 c2 c3 : Int) :
    c1 * (h2 * c3 - h3 * c2) + c2 * (h3 * c1 - h1 * c3) + c3 * (h1 * c2 - h2 * c1) = 0 := by grind

theorem euler_rigid_body_energy_conservation_int (m1 m2 m3 a1 a2 a3 : Int) :
    (a1 * m1) * (m2 * (a3 * m3) - m3 * (a2 * m2)) +
    (a2 * m2) * (m3 * (a1 * m1) - m1 * (a3 * m3)) +
    (a3 * m3) * (m1 * (a2 * m2) - m2 * (a1 * m1)) = 0 := by grind

theorem euler_rigid_body_casimir_conservation_int (m1 m2 m3 a1 a2 a3 : Int) :
    m1 * (m2 * (a3 * m3) - m3 * (a2 * m2)) +
    m2 * (m3 * (a1 * m1) - m1 * (a3 * m3)) +
    m3 * (m1 * (a2 * m2) - m2 * (a1 * m1)) = 0 := by grind

theorem so3_axis_rotation_casimir_norm_int (c s m1 m2 m3 k : Int) (h : c * c + s * s = k) :
    (c * m1 - s * m2) * (c * m1 - s * m2) + (s * m1 + c * m2) * (s * m1 + c * m2) + k * (m3 * m3) =
      k * (m1 * m1 + m2 * m2 + m3 * m3) := by grind

theorem arnold_minor_axis_stability_pos_int (a1 a2 a3 dm2 dm3 : Int)
    (h12 : a1 < a2) (h13 : a1 < a3) :
    0 ≤ (a2 - a1) * (dm2 * dm2) + (a3 - a1) * (dm3 * dm3) := by
  have s2 := lp_sq_nonneg dm2
  have s3 := lp_sq_nonneg dm3
  have p2 : 0 ≤ (a2 - a1) * (dm2 * dm2) := Int.mul_nonneg (by omega) s2
  have p3 : 0 ≤ (a3 - a1) * (dm3 * dm3) := Int.mul_nonneg (by omega) s3
  omega

theorem arnold_major_axis_stability_pos_int (a1 a2 a3 dm1 dm2 : Int)
    (h13 : a1 < a3) (h23 : a2 < a3) :
    0 ≤ (a3 - a1) * (dm1 * dm1) + (a3 - a2) * (dm2 * dm2) := by
  have s1 := lp_sq_nonneg dm1
  have s2 := lp_sq_nonneg dm2
  have p1 : 0 ≤ (a3 - a1) * (dm1 * dm1) := Int.mul_nonneg (by omega) s1
  have p2 : 0 ≤ (a3 - a2) * (dm2 * dm2) := Int.mul_nonneg (by omega) s2
  omega

theorem dzhanibekov_intermediate_axis_saddle_int (a1 a2 a3 : Int)
    (h12 : a1 < a2) (h23 : a2 < a3) :
    (a1 - a2) * (a3 - a2) < 0 := by
  have hneg : a1 - a2 < 0 := by omega
  have hpos : 0 < a3 - a2 := by omega
  have hm : 0 < (a2 - a1) * (a3 - a2) := Int.mul_pos (by omega) hpos
  grind

theorem spherical_top_zero_torque_int (a m1 m2 m3 : Int) :
    m2 * (a * m3) - m3 * (a * m2) = 0 ∧
    m3 * (a * m1) - m1 * (a * m3) = 0 ∧
    m1 * (a * m2) - m2 * (a * m1) = 0 := by grind

theorem zeitlin_2x2_commutator_trace_zero_int (a b c d w1 w2 w3 w4 : Int) :
    ((a * w1 + b * w3) - (w1 * a + w2 * c)) + ((c * w2 + d * w4) - (w3 * b + w4 * d)) = 0 := by grind

theorem zeitlin_2x2_quadratic_enstrophy_conservation_int (a b c d w1 w2 w3 w4 : Int) :
    let c11 := (a * w1 + b * w3) - (w1 * a + w2 * c)
    let c12 := (a * w2 + b * w4) - (w1 * b + w2 * d)
    let c21 := (c * w1 + d * w3) - (w3 * a + w4 * c)
    let c22 := (c * w2 + d * w4) - (w3 * b + w4 * d)
    w1 * c11 + w2 * c21 + w3 * c12 + w4 * c22 = 0 := by grind

theorem casimir_shift_invariance_int (m1 m2 m3 h1 h2 h3 lam : Int) :
    (h1 + lam * m1) * (m2 * (h3 + lam * m3) - m3 * (h2 + lam * m2)) +
    (h2 + lam * m2) * (m3 * (h1 + lam * m1) - m1 * (h3 + lam * m3)) +
    (h3 + lam * m3) * (m1 * (h2 + lam * m2) - m2 * (h1 + lam * m1)) = 0 := by grind

theorem euler_step_inflates_casimir_norm_int (m1 m2 m3 v1 v2 v3 h : Int)
    (horth : m1 * v1 + m2 * v2 + m3 * v3 = 0) :
    (m1 + h * v1) * (m1 + h * v1) + (m2 + h * v2) * (m2 + h * v2) + (m3 + h * v3) * (m3 + h * v3) =
      (m1 * m1 + m2 * m2 + m3 * m3) + h * h * (v1 * v1 + v2 * v2 + v3 * v3) := by grind

theorem false_intermediate_axis_arnold_psd_disproof :
    ¬ (∀ a1 a2 a3 dm1 dm3 : Int, a1 < a2 → a2 < a3 → 0 ≤ (a1 - a2) * (dm1 * dm1) + (a3 - a2) * (dm3 * dm3)) := by
  intro h
  have h1 := h 1 2 3 2 0 (by omega) (by omega)
  omega

theorem false_explicit_euler_preserves_casimir_disproof :
    ¬ (∀ m1 v2 h : Int, h ≠ 0 → v2 ≠ 0 → (m1 * m1 + (h * v2) * (h * v2)) = m1 * m1) := by
  intro h
  have h1 := h 1 1 1 (by omega) (by omega)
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

theorem holiday_sos_zeitlin_enstrophy_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
  have h_id : 61900713908666071879440 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) = 7737589238583258984930 * ((8 * x_0 + (-2) * x_1 + (-1) * x_5) * (8 * x_0 + (-2) * x_1 + (-1) * x_5)) + 515839282572217265662 * ((30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6) * (30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6)) + 36845663040872661833 * ((112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7) * (112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7)) + 2644425577096124055 * ((418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8) * (418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8)) + 189856195278696086 * ((1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9) * (1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9)) + 3233635792783594 * ((12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9) * (12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9)) + 14021769615139 * ((179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9) * (179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9)) + 65628878861 * ((2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9) * (2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9)) + 1226711132010 * ((606284 * x_8 + (-169689) * x_9) * (606284 * x_8 + (-169689) * x_9)) + 451589264139888920395350 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 7737589238583258984930 * ((8 * x_0 + (-2) * x_1 + (-1) * x_5) * (8 * x_0 + (-2) * x_1 + (-1) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 515839282572217265662 * ((30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6) * (30 * x_1 + (-8) * x_2 + (-1) * x_5 + (-4) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 36845663040872661833 * ((112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7) * (112 * x_2 + (-30) * x_3 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 2644425577096124055 * ((418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8) * (418 * x_3 + (-112) * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 189856195278696086 * ((1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9) * (1560 * x_4 + (-1) * x_5 + (-4) * x_6 + (-15) * x_7 + (-56) * x_8 + (-209) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 3233635792783594 * ((12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9) * (12271 * x_5 + (-3176) * x_6 + (-15) * x_7 + (-4) * x_8 + (-1) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 14021769615139 * ((179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9) * (179880 * x_6 + (-50089) * x_7 + (-268) * x_8 + (-67) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 65628878861 * ((2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9) * (2621729 * x_7 + (-734452) * x_8 + (-3733) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_8 : 0 <= 1226711132010 * ((606284 * x_8 + (-169689) * x_9) * (606284 * x_8 + (-169689) * x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_9 : 0 <= 451589264139888920395350 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 61900713908666071879440 * (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact ultron_sos_cert_pos_of_mul 61900713908666071879440 (8 * x_0 * x_0 + (-2) * x_0 * x_1 + (-1) * x_0 * x_5 + (-2) * x_1 * x_0 + 8 * x_1 * x_1 + (-2) * x_1 * x_2 + (-1) * x_1 * x_6 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-2) * x_2 * x_3 + (-1) * x_2 * x_7 + (-2) * x_3 * x_2 + 8 * x_3 * x_3 + (-2) * x_3 * x_4 + (-1) * x_3 * x_8 + (-2) * x_4 * x_3 + 8 * x_4 * x_4 + (-1) * x_4 * x_9 + (-1) * x_5 * x_0 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-1) * x_6 * x_1 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_2 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + (-1) * x_8 * x_3 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_4 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_nambu_coadjoint_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) := by
  have h_id : 16546923573347031480 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) = 6618769429338812592 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) + 62441221031498232 * ((53 * x_1 + (-10) * x_2) * (53 * x_1 + (-10) * x_2)) + 2027312371152540 * ((308 * x_2 + (-53) * x_3) * (308 * x_2 + (-53) * x_3)) + 72257939254260 * ((1487 * x_3 + (-308) * x_4) * (1487 * x_3 + (-308) * x_4)) + 706926030440 * ((15741 * x_4 + (-2974) * x_5) * (15741 * x_4 + (-2974) * x_5)) + 22984060855 * ((91472 * x_5 + (-15741) * x_6) * (91472 * x_5 + (-15741) * x_6)) + 819240345 * ((441619 * x_6 + (-91472) * x_7) * (441619 * x_6 + (-91472) * x_7)) + 175161471473634445800 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 6618769429338812592 * ((5 * x_0 + (-1) * x_1) * (5 * x_0 + (-1) * x_1)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 62441221031498232 * ((53 * x_1 + (-10) * x_2) * (53 * x_1 + (-10) * x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 2027312371152540 * ((308 * x_2 + (-53) * x_3) * (308 * x_2 + (-53) * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 72257939254260 * ((1487 * x_3 + (-308) * x_4) * (1487 * x_3 + (-308) * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 706926030440 * ((15741 * x_4 + (-2974) * x_5) * (15741 * x_4 + (-2974) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 22984060855 * ((91472 * x_5 + (-15741) * x_6) * (91472 * x_5 + (-15741) * x_6)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_6 : 0 <= 819240345 * ((441619 * x_6 + (-91472) * x_7) * (441619 * x_6 + (-91472) * x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_7 : 0 <= 175161471473634445800 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 16546923573347031480 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact ultron_sos_cert_pos_of_mul 16546923573347031480 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 12 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 11 * x_7 * x_7) (by decide) h_scaled

-- Auto-compiled by Yggdrasil DirectAstBridgeV17 (Zero-LLM, Zero-Mathlib, Complete Proof)


theorem holiday_sos_arnold_energy_casimir_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
  have h_id : 18130647502690 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) = 1813064750269 * ((10 * x_0 + (-2) * x_1 + x_2) * (10 * x_0 + (-2) * x_1 + x_2)) + 68417537746 * ((53 * x_1 + (-9) * x_2 + 5 * x_3) * (53 * x_1 + (-9) * x_2 + 5 * x_3)) + 139173185 * ((1229 * x_2 + (-194) * x_3 + 106 * x_4) * (1229 * x_2 + (-194) * x_3 + 106 * x_4)) + 1248190 * ((11819 * x_3 + (-2264) * x_4 + 1229 * x_5) * (11819 * x_3 + (-2264) * x_4 + 1229 * x_5)) + 12290 * ((124819 * x_4 + (-21374) * x_5) * (124819 * x_4 + (-21374) * x_5)) + 210067792284450 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 1813064750269 * ((10 * x_0 + (-2) * x_1 + x_2) * (10 * x_0 + (-2) * x_1 + x_2)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 68417537746 * ((53 * x_1 + (-9) * x_2 + 5 * x_3) * (53 * x_1 + (-9) * x_2 + 5 * x_3)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 139173185 * ((1229 * x_2 + (-194) * x_3 + 106 * x_4) * (1229 * x_2 + (-194) * x_3 + 106 * x_4)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 1248190 * ((11819 * x_3 + (-2264) * x_4 + 1229 * x_5) * (11819 * x_3 + (-2264) * x_4 + 1229 * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 12290 * ((124819 * x_4 + (-21374) * x_5) * (124819 * x_4 + (-21374) * x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 210067792284450 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (ultron_sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 18130647502690 * (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact ultron_sos_cert_pos_of_mul 18130647502690 (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 11 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 11 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) (by decide) h_scaled

end HolidayLiePoissonNambuVerified

#print axioms HolidayLiePoissonNambuVerified.so3_lie_poisson_jacobi_int
#print axioms HolidayLiePoissonNambuVerified.nambu_3bracket_antisym_12_int
#print axioms HolidayLiePoissonNambuVerified.nambu_3bracket_antisym_23_int
#print axioms HolidayLiePoissonNambuVerified.nambu_hamiltonian_conservation_int
#print axioms HolidayLiePoissonNambuVerified.nambu_casimir_conservation_int
#print axioms HolidayLiePoissonNambuVerified.euler_rigid_body_energy_conservation_int
#print axioms HolidayLiePoissonNambuVerified.euler_rigid_body_casimir_conservation_int
#print axioms HolidayLiePoissonNambuVerified.so3_axis_rotation_casimir_norm_int
#print axioms HolidayLiePoissonNambuVerified.arnold_minor_axis_stability_pos_int
#print axioms HolidayLiePoissonNambuVerified.arnold_major_axis_stability_pos_int
#print axioms HolidayLiePoissonNambuVerified.dzhanibekov_intermediate_axis_saddle_int
#print axioms HolidayLiePoissonNambuVerified.spherical_top_zero_torque_int
#print axioms HolidayLiePoissonNambuVerified.zeitlin_2x2_commutator_trace_zero_int
#print axioms HolidayLiePoissonNambuVerified.zeitlin_2x2_quadratic_enstrophy_conservation_int
#print axioms HolidayLiePoissonNambuVerified.casimir_shift_invariance_int
#print axioms HolidayLiePoissonNambuVerified.euler_step_inflates_casimir_norm_int
#print axioms HolidayLiePoissonNambuVerified.false_intermediate_axis_arnold_psd_disproof
#print axioms HolidayLiePoissonNambuVerified.false_explicit_euler_preserves_casimir_disproof
#print axioms HolidayLiePoissonNambuVerified.holiday_sos_zeitlin_enstrophy_10x10
#print axioms HolidayLiePoissonNambuVerified.holiday_sos_nambu_coadjoint_8x8
#print axioms HolidayLiePoissonNambuVerified.holiday_sos_arnold_energy_casimir_6x6
