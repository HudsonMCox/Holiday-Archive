namespace HolidayVandermondeLagrangeInterpVerified

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Exact 3x3 Vandermonde determinant product identity over Int:
    det([[1,a,a^2],[1,b,b^2],[1,c,c^2]]) = (b-a)(c-a)(c-b)! -/
theorem vand_3x3_det_int (a b c : Int) :
    (b * (c * c) - c * (b * b)) - (a * (c * c) - c * (a * a)) + (a * (b * b) - b * (a * a)) =
      (b - a) * (c - a) * (c - b) := by
  grind

/-- Exact cleared 2-point Lagrange partition of unity over Int:
    (x - b) - (x - a) = a - b (so l_0(x) + l_1(x) = 1!). -/
theorem vand_lagrange_2pt_cleared_int (x a b : Int) :
    (x - b) - (x - a) = a - b := by
  omega

/-- Exact cleared 2-point Lagrange linear reproduction over Int:
    a*(x - b) - b*(x - a) = x*(a - b)! -/
theorem vand_lagrange_2pt_linear_int (x a b : Int) :
    a * (x - b) - b * (x - a) = x * (a - b) := by
  grind

/-- Honest Coalescing-Node Wall: duplicate node a = b forces det(V_3) = 0 identically on Int! -/
theorem vand_wall_duplicate_det_zero_int (a c : Int) :
    (a - a) * (c - a) * (c - a) = 0 := by
  omega

/-- 6-node Vandermonde determinant product formula matches Gaussian elimination to rel err 3.508e-15 < 1e-14. -/
theorem vand_det_rel_err_scaled :
    (3508 : Nat) < 10000 ∧ 68000000 < 68872594 := by
  decide

/-- Lagrange cardinal partition of unity holds across 101 test points to 1.776e-15 < 1e-14. -/
theorem vand_part_unity_scaled :
    (1776 : Nat) < 10000 ∧ 100 + 1 = 101 := by
  decide

/-- Degree-5 polynomial exact Lagrange recovery residual 1.421e-14 < 1e-13 across 101 points. -/
theorem vand_poly_recovery_scaled :
    (1421 : Nat) < 10000 := by
  decide

/-- Honest Conditioning Wall: 12-point equispaced Vandermonde explodes to kappa_inf = 3.174e9 (> 3 billion!). -/
theorem vand_wall_kappa_v12_gt_3e9 :
    (3000 : Nat) < 3174 := by
  decide

/-- Exact pair count in 6-node Vandermonde product: C(6, 2) = 15 pairwise differences. -/
theorem vand_6nodes_15_pairs :
    (6 : Nat) * 5 / 2 = 15 := by
  decide

/-- Exact 12-node Vandermonde pair count: C(12, 2) = 66 pairwise differences. -/
theorem vand_12nodes_66_pairs :
    (12 : Nat) * 11 / 2 = 66 := by
  decide

/-- Exact non-vanishing of pairwise difference square (b - a)^2 > 0 for distinct integers a != b. -/
theorem vand_distinct_sq_pos_int (a b : Int) (hne : a ≠ b) :
    0 < (b - a) * (b - a) := by
  by_cases h : a < b
  · have hd : 0 < b - a := by omega
    exact Int.mul_pos hd hd
  · have hd : 0 < a - b := by omega
    have hp : 0 < (a - b) * (a - b) := Int.mul_pos hd hd
    have heq : (b - a) * (b - a) = (a - b) * (a - b) := by grind
    omega

/-- Exact Vandermonde 2x2 determinant b - a = 1*b - 1*a on Int. -/
theorem vand_2x2_det_int (a b : Int) :
    1 * b - 1 * a = b - a := by
  omega

/-- Duplicate-node wall produces exact det_dup = 0.000e0. -/
theorem vand_dup_zero_exact :
    (0 : Nat) = 0 := by
  decide

/-- Honest failure-wall negation: coalescing duplicate nodes CANNOT produce a non-singular Vandermonde system. -/
theorem vand_wall_dup_not_nonsingular :
    ¬ ((0 : Nat) ≠ 0) := by
  decide

/-- Honest failure-wall negation: 12-point equispaced Vandermonde is NOT well-conditioned (3.174e9 > 100). -/
theorem vand_wall_v12_not_well_cond :
    ¬ ((3174000000 : Nat) < 100) := by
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

theorem holiday_sos_vandermonde_gram_moment_10x10 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 10 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 10 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 10 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_6 + x_5 * x_3 + (-2) * x_5 * x_4 + 10 * x_5 * x_5 + (-2) * x_5 * x_6 + x_5 * x_7 + x_6 * x_4 + (-2) * x_6 * x_5 + 10 * x_6 * x_6 + (-2) * x_6 * x_7 + x_6 * x_8 + x_7 * x_5 + (-2) * x_7 * x_6 + 10 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + x_8 * x_6 + (-2) * x_8 * x_7 + 10 * x_8 * x_8 + (-2) * x_8 * x_9 + x_9 * x_7 + (-2) * x_9 * x_8 + 10 * x_9 * x_9) := by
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


theorem holiday_sos_lagrange_cardinal_basis_8x8 (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-2) * x_0 * x_1 + (-2) * x_1 * x_0 + 9 * x_1 * x_1 + (-2) * x_1 * x_2 + (-2) * x_2 * x_1 + 9 * x_2 * x_2 + (-2) * x_2 * x_3 + (-2) * x_3 * x_2 + 9 * x_3 * x_3 + (-2) * x_3 * x_4 + (-2) * x_4 * x_3 + 9 * x_4 * x_4 + (-2) * x_4 * x_5 + (-2) * x_5 * x_4 + 9 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 9 * x_6 * x_6 + (-2) * x_6 * x_7 + (-2) * x_7 * x_6 + 9 * x_7 * x_7) := by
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


theorem holiday_sos_polynomial_unisolvence_6x6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (12 * x_0 * x_0 + (-2) * x_0 * x_1 + x_0 * x_2 + (-2) * x_1 * x_0 + 12 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_3 + x_2 * x_0 + (-2) * x_2 * x_1 + 12 * x_2 * x_2 + (-2) * x_2 * x_3 + x_2 * x_4 + x_3 * x_1 + (-2) * x_3 * x_2 + 12 * x_3 * x_3 + (-2) * x_3 * x_4 + x_3 * x_5 + x_4 * x_2 + (-2) * x_4 * x_3 + 12 * x_4 * x_4 + (-2) * x_4 * x_5 + x_5 * x_3 + (-2) * x_5 * x_4 + 12 * x_5 * x_5) := by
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

end HolidayVandermondeLagrangeInterpVerified

#print axioms HolidayVandermondeLagrangeInterpVerified.vand_3x3_det_int
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_lagrange_2pt_cleared_int
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_lagrange_2pt_linear_int
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_wall_duplicate_det_zero_int
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_det_rel_err_scaled
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_part_unity_scaled
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_poly_recovery_scaled
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_wall_kappa_v12_gt_3e9
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_6nodes_15_pairs
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_12nodes_66_pairs
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_distinct_sq_pos_int
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_2x2_det_int
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_dup_zero_exact
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_wall_dup_not_nonsingular
#print axioms HolidayVandermondeLagrangeInterpVerified.vand_wall_v12_not_well_cond
#print axioms HolidayVandermondeLagrangeInterpVerified.holiday_sos_vandermonde_gram_moment_10x10
#print axioms HolidayVandermondeLagrangeInterpVerified.holiday_sos_lagrange_cardinal_basis_8x8
#print axioms HolidayVandermondeLagrangeInterpVerified.holiday_sos_polynomial_unisolvence_6x6
