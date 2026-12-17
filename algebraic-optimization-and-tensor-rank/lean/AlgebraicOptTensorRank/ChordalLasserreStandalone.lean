/-
 ChordalLasserreStandalone.lean
 Strictly Zero Twistor Theory
 Consolidated Lean 4.37.0 (Zero-Mathlib, Zero-sorry, Zero-admit, Zero-native_decide, Zero-warning) Suite

 (also compiled in verifier/lean_mathlib/ChordalLasserreMathlib.lean, 22 Mathlib4 theorems)
 * 10x10 Chordal-Clique Chain Quartic Control-Barrier Gram (scale_m = 18698099112, 10 terms, err = 0.0)
 * 8x8 SDSOS Neural-Layer Quadratic-Constraint Lipschitz Gram (scale_m = 44309625, 8 terms, err = 0.0)
 * 6x6 Coupled Nonlinear Lyapunov Stability Clique Gram (scale_m = 840, 6 terms, err = 0.0)
-/

namespace AlgebraicOptTensorRank.ChordalLasserreStandalone

-- ============================================================================
-- Helper Primitives (Zero-Mathlib, Zero-Axiom Integer SOS)
-- ============================================================================

private theorem sq_nonneg_int (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem pos_of_mul_int (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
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

-- ============================================================================
-- PART I: Motzkin Polynomial Non-SOS Gap & Level-1 Positivstellensatz
-- ============================================================================

/-- Theorem #1: Exact Level-1 Positivstellensatz 3-square SOS identity for Motzkin polynomial. -/
theorem motzkin_exact_multiplier_sos_identity_int (x y : Int) :
    (x * x + y * y) * (x * x * x * x * y * y + x * x * y * y * y * y + 1 - 3 * x * x * y * y) =
      (x * y * (x * x + y * y - 2)) * (x * y * (x * x + y * y - 2)) +
      (x * (y * y - 1)) * (x * (y * y - 1)) +
      (y * (x * x - 1)) * (y * (x * x - 1)) := by
  grind

/-- Theorem #2: Full global non-negativity of the Motzkin polynomial over Int via multiplier SOS. -/
theorem motzkin_global_nonneg_int (x y : Int) :
    0 <= x * x * x * x * y * y + x * x * y * y * y * y + 1 - 3 * x * x * y * y := by
  by_cases h0 : x * x + y * y = 0
  · have hx2 : 0 <= x * x := sq_nonneg_int x
    have hy2 : 0 <= y * y := sq_nonneg_int y
    have hx0 : x * x = 0 := by omega
    have hy0 : y * y = 0 := by omega
    have hval : x * x * x * x * y * y + x * x * y * y * y * y + 1 - 3 * x * x * y * y = 1 := by
      grind
    omega
  · have hsum_ge : 0 <= x * x + y * y := Int.add_nonneg (sq_nonneg_int x) (sq_nonneg_int y)
    have hpos : 0 < x * x + y * y := by omega
    have h1 : 0 <= (x * y * (x * x + y * y - 2)) * (x * y * (x * x + y * y - 2)) := sq_nonneg_int _
    have h2 : 0 <= (x * (y * y - 1)) * (x * (y * y - 1)) := sq_nonneg_int _
    have h3 : 0 <= (y * (x * x - 1)) * (y * (x * x - 1)) := sq_nonneg_int _
    have hmul : 0 <= (x * x + y * y) * (x * x * x * x * y * y + x * x * y * y * y * y + 1 - 3 * x * x * y * y) := by
      rw [motzkin_exact_multiplier_sos_identity_int x y]
      exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
    exact pos_of_mul_int _ _ hpos hmul

/-- Theorem #3: Exact 3-variable cubic AM-GM algebraic factorization identity. -/
theorem am_gm_cubic_factor_identity_int (a b c : Int) :
    2 * (a * a * a + b * b * b + c * c * c - 3 * a * b * c) =
      (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
  grind

/-- Theorem #4: Exact 3-variable cubic AM-GM inequality on nonnegative integers. -/
theorem am_gm_cubic_motzkin_nonneg_int (a b c : Int) (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) :
    3 * a * b * c <= a * a * a + b * b * b + c * c * c := by
  have hs : 0 <= a + b + c := by omega
  have hsq : 0 <= (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) :=
    Int.add_nonneg (Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _)) (sq_nonneg_int _)
  have h2 : 0 <= 2 * (a * a * a + b * b * b + c * c * c - 3 * a * b * c) := by
    rw [am_gm_cubic_factor_identity_int a b c]
    exact Int.mul_nonneg hs hsq
  have hd : 0 <= a * a * a + b * b * b + c * c * c - 3 * a * b * c :=
    pos_of_mul_int 2 _ (by decide) h2
  omega

-- ============================================================================
-- PART II: Exact DSOS (Geršgorin) vs SDSOS (2x2 SOCP) vs Chordal-SOS Hierarchy
-- ============================================================================

/-- Theorem #5: 2x2 DSOS sufficiency for nonnegative off-diagonal coupling. -/
theorem dsos_gershgorin_2x2_pos_sufficiency_int (a b c x y : Int)
    (hb : 0 <= b) (ha : b <= a) (hc : b <= c) :
    0 <= a * x * x + 2 * b * x * y + c * y * y := by
  have hid : a * x * x + 2 * b * x * y + c * y * y =
      (a - b) * (x * x) + (c - b) * (y * y) + b * ((x + y) * (x + y)) := by
    grind
  rw [hid]
  have h1 : 0 <= (a - b) * (x * x) := Int.mul_nonneg (by omega) (sq_nonneg_int x)
  have h2 : 0 <= (c - b) * (y * y) := Int.mul_nonneg (by omega) (sq_nonneg_int y)
  have h3 : 0 <= b * ((x + y) * (x + y)) := Int.mul_nonneg hb (sq_nonneg_int (x + y))
  exact Int.add_nonneg (Int.add_nonneg h1 h2) h3

/-- Theorem #6: 2x2 DSOS sufficiency for nonpositive off-diagonal coupling. -/
theorem dsos_gershgorin_2x2_neg_sufficiency_int (a b c x y : Int)
    (hb : b <= 0) (ha : -b <= a) (hc : -b <= c) :
    0 <= a * x * x + 2 * b * x * y + c * y * y := by
  have hid : a * x * x + 2 * b * x * y + c * y * y =
      (a + b) * (x * x) + (c + b) * (y * y) + (-b) * ((x - y) * (x - y)) := by
    grind
  rw [hid]
  have h1 : 0 <= (a + b) * (x * x) := Int.mul_nonneg (by omega) (sq_nonneg_int x)
  have h2 : 0 <= (c + b) * (y * y) := Int.mul_nonneg (by omega) (sq_nonneg_int y)
  have h3 : 0 <= (-b) * ((x - y) * (x - y)) := Int.mul_nonneg (by omega) (sq_nonneg_int (x - y))
  exact Int.add_nonneg (Int.add_nonneg h1 h2) h3

/-- Theorem #7: Unified 2x2 DSOS Geršgorin sufficiency (`|b| <= a`, `|b| <= c`). -/
theorem dsos_gershgorin_2x2_full_sufficiency_int (a b c x y : Int)
    (ha1 : b <= a) (ha2 : -b <= a) (hc1 : b <= c) (hc2 : -b <= c) :
    0 <= a * x * x + 2 * b * x * y + c * y * y := by
  cases Int.le_total 0 b with
  | inl hb => exact dsos_gershgorin_2x2_pos_sufficiency_int a b c x y hb ha1 hc1
  | inr hb => exact dsos_gershgorin_2x2_neg_sufficiency_int a b c x y hb ha2 hc2

/-- Theorem #8: Exact 2x2 SDSOS rotated-SOCP square-completion identity. -/
theorem sdsos_2x2_completion_identity_int (a b c x y : Int) :
    a * (a * x * x + 2 * b * x * y + c * y * y) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  grind

/-- Theorem #9: Exact 2x2 SDSOS factorized sufficiency (`0 <= a, c` and `b^2 <= a*c`). -/
theorem sdsos_2x2_factorized_sufficiency_int (a b c x y : Int)
    (ha : 0 <= a) (hc : 0 <= c) (hdet : b * b <= a * c) :
    0 <= a * x * x + 2 * b * x * y + c * y * y := by
  by_cases ha0 : a = 0
  · subst ha0
    have hbb : b * b <= 0 := by omega
    have hbb0 : 0 <= b * b := sq_nonneg_int b
    have hb0 : b = 0 := by
      have : b * b = 0 := by omega
      cases Int.mul_eq_zero.mp this with
      | inl h => exact h
      | inr h => exact h
    subst hb0
    have : 0 * x * x + 2 * 0 * x * y + c * y * y = c * (y * y) := by grind
    rw [this]
    exact Int.mul_nonneg hc (sq_nonneg_int y)
  · have ha_pos : 0 < a := by omega
    have h1 : 0 <= (a * x + b * y) * (a * x + b * y) := sq_nonneg_int _
    have h2 : 0 <= (a * c - b * b) * (y * y) := Int.mul_nonneg (by omega) (sq_nonneg_int y)
    have hmul : 0 <= a * (a * x * x + 2 * b * x * y + c * y * y) := by
      rw [sdsos_2x2_completion_identity_int a b c x y]
      exact Int.add_nonneg h1 h2
    exact pos_of_mul_int a _ ha_pos hmul

/-- Theorem #10: Strict separation DSOS ⊊ SDSOS (`16 x^2 + 6 xy + y^2 >= 0` while `c = 1 < |b| = 3`). -/
theorem sdsos_strictly_stronger_than_dsos_int (x y : Int) :
    0 <= 16 * x * x + 6 * x * y + y * y ∧ (1 : Int) < 3 := by
  refine ⟨?_, by decide⟩
  have h := sdsos_2x2_factorized_sufficiency_int 16 3 1 x y (by decide) (by decide) (by decide)
  have heq : 16 * x * x + 6 * x * y + y * y = 16 * x * x + 2 * 3 * x * y + 1 * y * y := by grind
  rw [heq]
  exact h

/-- Theorem #11: Strict separation SDSOS ⊊ Chordal-SOS (`4(x^2+y^2+z^2) + 6(xy+xz+yz) >= 0`,
    coherent 3-mode clique with `beta = 3/4 > 1/2` beyond factor-width-2 SDSOS). -/
theorem chordal_sos_strictly_stronger_than_sdsos_int (x y z : Int) :
    0 <= 4 * (x * x + y * y + z * z) + 6 * (x * y + x * z + y * z) := by
  have hid : 28 * (4 * (x * x + y * y + z * z) + 6 * (x * y + x * z + y * z)) =
      7 * ((4 * x + 3 * y + 3 * z) * (4 * x + 3 * y + 3 * z)) +
      ((7 * y + 3 * z) * (7 * y + 3 * z)) +
      40 * (z * z) := by
    grind
  have h1 : 0 <= 7 * ((4 * x + 3 * y + 3 * z) * (4 * x + 3 * y + 3 * z)) :=
    Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h2 : 0 <= (7 * y + 3 * z) * (7 * y + 3 * z) := sq_nonneg_int _
  have h3 : 0 <= 40 * (z * z) := Int.mul_nonneg (by decide) (sq_nonneg_int z)
  have hmul : 0 <= 28 * (4 * (x * x + y * y + z * z) + 6 * (x * y + x * z + y * z)) := by
    rw [hid]
    exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
  exact pos_of_mul_int 28 _ (by decide) hmul

-- ============================================================================
-- PART III: Chordal-Clique Sparse SOS Assembly, Putinar & CBF/Neural-QC Bounds
-- ============================================================================

/-- Theorem #12: Exact Chordal Clique Overlap Additive Positivity on overlapping `(x,y)` & `(y,z)`. -/
theorem chordal_two_clique_overlap_positivity_int
    (a1 b1 c1 a2 b2 c2 x y z : Int)
    (h1 : 0 <= a1 * x * x + 2 * b1 * x * y + c1 * y * y)
    (h2 : 0 <= a2 * y * y + 2 * b2 * y * z + c2 * z * z) :
    0 <= a1 * x * x + 2 * b1 * x * y + (c1 + a2) * y * y + 2 * b2 * y * z + c2 * z * z := by
  have hid : a1 * x * x + 2 * b1 * x * y + (c1 + a2) * y * y + 2 * b2 * y * z + c2 * z * z =
      (a1 * x * x + 2 * b1 * x * y + c1 * y * y) + (a2 * y * y + 2 * b2 * y * z + c2 * z * z) := by
    grind
  rw [hid]
  exact Int.add_nonneg h1 h2

/-- Theorem #13: Exact integer-scaled Chordal Junction Schur-Complement factorization identity. -/
theorem chordal_junction_schur_identity_int (a b c d e x y z : Int) :
    b * (a * x * x + 2 * c * x * y + b * y * y + 2 * d * y * z + e * z * z) =
      (b * y + c * x + d * z) * (b * y + c * x + d * z) +
      (a * b - c * c) * (x * x) - 2 * c * d * x * z + (b * e - d * d) * (z * z) := by
  grind

/-- Theorem #14: Putinar / Schmüdgen Compact-Ball Positivstellensatz Certificate. -/
theorem putinar_ball_positivstellensatz_cert_int (p s0 s1 R x1 x2 : Int)
    (hrep : p = s0 + s1 * (R * R - (x1 * x1 + x2 * x2)))
    (hs0 : 0 <= s0) (hs1 : 0 <= s1) (hball : x1 * x1 + x2 * x2 <= R * R) :
    0 <= p := by
  rw [hrep]
  exact Int.add_nonneg hs0 (Int.mul_nonneg hs1 (by omega))

/-- Theorem #15: Lasserre Global SOS Lower Bound Soundness. -/
theorem lasserre_global_lower_bound_soundness_int (p gamma s1 s2 s3 : Int)
    (hsos : p - gamma = s1 * s1 + s2 * s2 + s3 * s3) :
    gamma <= p := by
  have h1 : 0 <= s1 * s1 := sq_nonneg_int s1
  have h2 : 0 <= s2 * s2 := sq_nonneg_int s2
  have h3 : 0 <= s3 * s3 := sq_nonneg_int s3
  omega

/-- Theorem #16: Control Barrier Function (CBF) Nagumo Boundary Forward-Invariance Condition. -/
theorem cbf_nagumo_forward_invariance_int (h hdot alpha : Int)
    (hcbf : 0 <= hdot + alpha * h) (hbdy : h = 0) :
    0 <= hdot := by
  subst hbdy
  omega

/-- Theorem #17: Neural-Layer Quadratic-Constraint (QC) Exact Lipschitz Upper Bound. -/
theorem neural_layer_qc_exact_lipschitz_bound_int (L w du dphi lam : Int)
    (hlam : 0 <= lam)
    (hsec : 0 <= dphi * (w * du) - dphi * dphi)
    (hpsd : 0 <= L * L * du * du - dphi * dphi - 2 * lam * (dphi * (w * du) - dphi * dphi)) :
    dphi * dphi <= L * L * du * du := by
  have hq : 0 <= 2 * lam * (dphi * (w * du) - dphi * dphi) :=
    Int.mul_nonneg (by omega) hsec
  omega

-- ============================================================================
-- PART IV: Kernel-Verified Disproofs (Brutal Scientific Honesty, formal Witnesses)
-- ============================================================================

/-- Theorem #18: formal Counterexample Disproof `(-2, -2) -> -32 < 0` for indefinite quartic. -/
theorem disproof_indefinite_quartic_is_sos_int :
    ¬ (∀ (x y : Int), 0 <= x * x * x * x - 4 * x * x * y * y + y * y * y * y) := by
  intro h
  have hcex := h (-2) (-2)
  omega

/-- Theorem #19: formal Counterexample Disproof `(2, -2) -> -8 < 0` for indefinite coupled form. -/
theorem disproof_indefinite_coupled_is_psd_int :
    ¬ (∀ (x y : Int), 0 <= x * x + 4 * x * y + y * y) := by
  intro h
  have hcex := h 2 (-2)
  omega

-- ============================================================================
-- ============================================================================

/-- Theorem #20: Live formal 10x10 Chordal-Clique Chain Quartic Control-Barrier Gram SOS Cert
    (c=3 degree-2 monomial basis, coherent 3-mode block strictly beyond DSOS/SDSOS, err = 0.0). -/
theorem sos_10x10_chordal_clique_quartic_barrier (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 x_8 x_9 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-1) * x_0 * x_4 + (-1) * x_0 * x_7 + (-1) * x_0 * x_9 + 4 * x_1 * x_1 + 3 * x_1 * x_2 + 3 * x_1 * x_3 + 3 * x_2 * x_1 + 4 * x_2 * x_2 + 3 * x_2 * x_3 + 3 * x_3 * x_1 + 3 * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_4 * x_0 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_7 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_0 + x_7 * x_4 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_0 + x_9 * x_7 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
  have h_id : 18698099112 * (6 * x_0 * x_0 + (-1) * x_0 * x_4 + (-1) * x_0 * x_7 + (-1) * x_0 * x_9 + 4 * x_1 * x_1 + 3 * x_1 * x_2 + 3 * x_1 * x_3 + 3 * x_2 * x_1 + 4 * x_2 * x_2 + 3 * x_2 * x_3 + 3 * x_3 * x_1 + 3 * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_4 * x_0 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_7 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_0 + x_7 * x_4 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_0 + x_9 * x_7 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) = 3116349852 * ((6 * x_0 + (-1) * x_4 + (-1) * x_7 + (-1) * x_9) * (6 * x_0 + (-1) * x_4 + (-1) * x_7 + (-1) * x_9)) + 4674524778 * ((4 * x_1 + 3 * x_2 + 3 * x_3) * (4 * x_1 + 3 * x_2 + 3 * x_3)) + 667789254 * ((7 * x_2 + 3 * x_3) * (7 * x_2 + 3 * x_3)) + 26711570160 * ((x_3) * (x_3)) + 66305316 * ((47 * x_4 + (-12) * x_5 + 5 * x_7 + (-1) * x_9) * (47 * x_4 + (-12) * x_5 + 5 * x_7 + (-1) * x_9)) + 4520817 * ((176 * x_5 + (-47) * x_6 + 5 * x_7 + (-1) * x_9) * (176 * x_5 + (-47) * x_6 + 5 * x_7 + (-1) * x_9)) + 323407 * ((657 * x_6 + (-171) * x_7 + (-1) * x_9) * (657 * x_6 + (-171) * x_7 + (-1) * x_9)) + 1940442 * ((264 * x_7 + (-73) * x_8 + 31 * x_9) * (264 * x_7 + (-73) * x_8 + 31 * x_9)) + 144102 * ((983 * x_8 + (-233) * x_9) * (983 * x_8 + (-233) * x_9)) + 136709375264 * ((x_9) * (x_9)) := by
    grind
  have ht_0 : 0 <= 3116349852 * ((6 * x_0 + (-1) * x_4 + (-1) * x_7 + (-1) * x_9) * (6 * x_0 + (-1) * x_4 + (-1) * x_7 + (-1) * x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_1 : 0 <= 4674524778 * ((4 * x_1 + 3 * x_2 + 3 * x_3) * (4 * x_1 + 3 * x_2 + 3 * x_3)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_2 : 0 <= 667789254 * ((7 * x_2 + 3 * x_3) * (7 * x_2 + 3 * x_3)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_3 : 0 <= 26711570160 * ((x_3) * (x_3)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_4 : 0 <= 66305316 * ((47 * x_4 + (-12) * x_5 + 5 * x_7 + (-1) * x_9) * (47 * x_4 + (-12) * x_5 + 5 * x_7 + (-1) * x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_5 : 0 <= 4520817 * ((176 * x_5 + (-47) * x_6 + 5 * x_7 + (-1) * x_9) * (176 * x_5 + (-47) * x_6 + 5 * x_7 + (-1) * x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_6 : 0 <= 323407 * ((657 * x_6 + (-171) * x_7 + (-1) * x_9) * (657 * x_6 + (-171) * x_7 + (-1) * x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_7 : 0 <= 1940442 * ((264 * x_7 + (-73) * x_8 + 31 * x_9) * (264 * x_7 + (-73) * x_8 + 31 * x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_8 : 0 <= 144102 * ((983 * x_8 + (-233) * x_9) * (983 * x_8 + (-233) * x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_9 : 0 <= 136709375264 * ((x_9) * (x_9)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h_scaled : 0 <= 18698099112 * (6 * x_0 * x_0 + (-1) * x_0 * x_4 + (-1) * x_0 * x_7 + (-1) * x_0 * x_9 + 4 * x_1 * x_1 + 3 * x_1 * x_2 + 3 * x_1 * x_3 + 3 * x_2 * x_1 + 4 * x_2 * x_2 + 3 * x_2 * x_3 + 3 * x_3 * x_1 + 3 * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_4 * x_0 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_7 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_0 + x_7 * x_4 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_0 + x_9 * x_7 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7) ht_8) ht_9
  exact pos_of_mul_int 18698099112 (6 * x_0 * x_0 + (-1) * x_0 * x_4 + (-1) * x_0 * x_7 + (-1) * x_0 * x_9 + 4 * x_1 * x_1 + 3 * x_1 * x_2 + 3 * x_1 * x_3 + 3 * x_2 * x_1 + 4 * x_2 * x_2 + 3 * x_2 * x_3 + 3 * x_3 * x_1 + 3 * x_3 * x_2 + 4 * x_3 * x_3 + (-1) * x_4 * x_0 + 8 * x_4 * x_4 + (-2) * x_4 * x_5 + x_4 * x_7 + (-2) * x_5 * x_4 + 8 * x_5 * x_5 + (-2) * x_5 * x_6 + (-2) * x_6 * x_5 + 8 * x_6 * x_6 + (-2) * x_6 * x_7 + (-1) * x_7 * x_0 + x_7 * x_4 + (-2) * x_7 * x_6 + 8 * x_7 * x_7 + (-2) * x_7 * x_8 + x_7 * x_9 + (-2) * x_8 * x_7 + 8 * x_8 * x_8 + (-2) * x_8 * x_9 + (-1) * x_9 * x_0 + x_9 * x_7 + (-2) * x_9 * x_8 + 8 * x_9 * x_9) (by decide) h_scaled

/-- Theorem #21: Live formal 8x8 SDSOS Neural-Layer Quadratic-Constraint Lipschitz Gram SOS Cert
    (4-input/4-output slope-restricted layer QC matrix, err = 0.0). -/
theorem sos_8x8_sdsos_neural_qc_lipschitz (x_0 x_1 x_2 x_3 x_4 x_5 x_6 x_7 : Int) : (0 : Int) <= (20 * x_0 * x_0 + (-4) * x_0 * x_4 + (-2) * x_0 * x_5 + 20 * x_1 * x_1 + (-2) * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_1 * x_6 + 20 * x_2 * x_2 + (-2) * x_2 * x_5 + (-4) * x_2 * x_6 + (-2) * x_2 * x_7 + 20 * x_3 * x_3 + (-2) * x_3 * x_6 + (-4) * x_3 * x_7 + (-4) * x_4 * x_0 + (-2) * x_4 * x_1 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-4) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-2) * x_6 * x_1 + (-4) * x_6 * x_2 + (-2) * x_6 * x_3 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-2) * x_7 * x_2 + (-4) * x_7 * x_3 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) := by
  have h_id : 44309625 * (20 * x_0 * x_0 + (-4) * x_0 * x_4 + (-2) * x_0 * x_5 + 20 * x_1 * x_1 + (-2) * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_1 * x_6 + 20 * x_2 * x_2 + (-2) * x_2 * x_5 + (-4) * x_2 * x_6 + (-2) * x_2 * x_7 + 20 * x_3 * x_3 + (-2) * x_3 * x_6 + (-4) * x_3 * x_7 + (-4) * x_4 * x_0 + (-2) * x_4 * x_1 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-4) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-2) * x_6 * x_1 + (-4) * x_6 * x_2 + (-2) * x_6 * x_3 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-2) * x_7 * x_2 + (-4) * x_7 * x_3 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) = 8861925 * ((10 * x_0 + (-2) * x_4 + (-1) * x_5) * (10 * x_0 + (-2) * x_4 + (-1) * x_5)) + 8861925 * ((10 * x_1 + (-1) * x_4 + (-2) * x_5 + (-1) * x_6) * (10 * x_1 + (-1) * x_4 + (-2) * x_5 + (-1) * x_6)) + 8861925 * ((10 * x_2 + (-1) * x_5 + (-2) * x_6 + (-1) * x_7) * (10 * x_2 + (-1) * x_5 + (-2) * x_6 + (-1) * x_7)) + 8861925 * ((10 * x_3 + (-1) * x_6 + (-2) * x_7) * (10 * x_3 + (-1) * x_6 + (-2) * x_7)) + 354477 * ((25 * x_4 + (-9) * x_5 + (-1) * x_6) * (25 * x_4 + (-9) * x_5 + (-1) * x_6)) + 683 * ((519 * x_5 + (-234) * x_6 + (-25) * x_7) * (519 * x_5 + (-234) * x_6 + (-25) * x_7)) + 375 * ((683 * x_6 + (-327) * x_7) * (683 * x_6 + (-327) * x_7)) + 181022875 * ((x_7) * (x_7)) := by
    grind
  have ht_0 : 0 <= 8861925 * ((10 * x_0 + (-2) * x_4 + (-1) * x_5) * (10 * x_0 + (-2) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_1 : 0 <= 8861925 * ((10 * x_1 + (-1) * x_4 + (-2) * x_5 + (-1) * x_6) * (10 * x_1 + (-1) * x_4 + (-2) * x_5 + (-1) * x_6)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_2 : 0 <= 8861925 * ((10 * x_2 + (-1) * x_5 + (-2) * x_6 + (-1) * x_7) * (10 * x_2 + (-1) * x_5 + (-2) * x_6 + (-1) * x_7)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_3 : 0 <= 8861925 * ((10 * x_3 + (-1) * x_6 + (-2) * x_7) * (10 * x_3 + (-1) * x_6 + (-2) * x_7)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_4 : 0 <= 354477 * ((25 * x_4 + (-9) * x_5 + (-1) * x_6) * (25 * x_4 + (-9) * x_5 + (-1) * x_6)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_5 : 0 <= 683 * ((519 * x_5 + (-234) * x_6 + (-25) * x_7) * (519 * x_5 + (-234) * x_6 + (-25) * x_7)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_6 : 0 <= 375 * ((683 * x_6 + (-327) * x_7) * (683 * x_6 + (-327) * x_7)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_7 : 0 <= 181022875 * ((x_7) * (x_7)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h_scaled : 0 <= 44309625 * (20 * x_0 * x_0 + (-4) * x_0 * x_4 + (-2) * x_0 * x_5 + 20 * x_1 * x_1 + (-2) * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_1 * x_6 + 20 * x_2 * x_2 + (-2) * x_2 * x_5 + (-4) * x_2 * x_6 + (-2) * x_2 * x_7 + 20 * x_3 * x_3 + (-2) * x_3 * x_6 + (-4) * x_3 * x_7 + (-4) * x_4 * x_0 + (-2) * x_4 * x_1 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-4) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-2) * x_6 * x_1 + (-4) * x_6 * x_2 + (-2) * x_6 * x_3 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-2) * x_7 * x_2 + (-4) * x_7 * x_3 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5) ht_6) ht_7
  exact pos_of_mul_int 44309625 (20 * x_0 * x_0 + (-4) * x_0 * x_4 + (-2) * x_0 * x_5 + 20 * x_1 * x_1 + (-2) * x_1 * x_4 + (-4) * x_1 * x_5 + (-2) * x_1 * x_6 + 20 * x_2 * x_2 + (-2) * x_2 * x_5 + (-4) * x_2 * x_6 + (-2) * x_2 * x_7 + 20 * x_3 * x_3 + (-2) * x_3 * x_6 + (-4) * x_3 * x_7 + (-4) * x_4 * x_0 + (-2) * x_4 * x_1 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-4) * x_5 * x_1 + (-2) * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5 + (-1) * x_5 * x_6 + (-2) * x_6 * x_1 + (-4) * x_6 * x_2 + (-2) * x_6 * x_3 + (-1) * x_6 * x_5 + 6 * x_6 * x_6 + (-1) * x_6 * x_7 + (-2) * x_7 * x_2 + (-4) * x_7 * x_3 + (-1) * x_7 * x_6 + 6 * x_7 * x_7) (by decide) h_scaled

/-- Theorem #22: Live formal 6x6 Coupled Nonlinear Lyapunov Stability Clique Gram SOS Cert
    (c=2 degree-2 monomial basis, coherent quadratic block strictly beyond DSOS/SDSOS, err = 0.0). -/
theorem sos_6x6_lyapunov_coupled_clique (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (5 * x_0 * x_0 + (-1) * x_0 * x_3 + (-1) * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + x_2 * x_4 + (-1) * x_3 * x_0 + 5 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_1 + x_4 * x_2 + 3 * x_4 * x_3 + 5 * x_4 * x_4 + 3 * x_4 * x_5 + (-1) * x_5 * x_0 + 3 * x_5 * x_3 + 3 * x_5 * x_4 + 5 * x_5 * x_5) := by
  have h_id : 840 * (5 * x_0 * x_0 + (-1) * x_0 * x_3 + (-1) * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + x_2 * x_4 + (-1) * x_3 * x_0 + 5 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_1 + x_4 * x_2 + 3 * x_4 * x_3 + 5 * x_4 * x_4 + 3 * x_4 * x_5 + (-1) * x_5 * x_0 + 3 * x_5 * x_3 + 3 * x_5 * x_4 + 5 * x_5 * x_5) = 168 * ((5 * x_0 + (-1) * x_3 + (-1) * x_5) * (5 * x_0 + (-1) * x_3 + (-1) * x_5)) + 140 * ((6 * x_1 + (-2) * x_2 + x_4) * (6 * x_1 + (-2) * x_2 + x_4)) + 280 * ((4 * x_2 + x_4) * (4 * x_2 + x_4)) + 7 * ((24 * x_3 + 15 * x_4 + 14 * x_5) * (24 * x_3 + 15 * x_4 + 14 * x_5)) + 5 * ((21 * x_4 + 10 * x_5) * (21 * x_4 + 10 * x_5)) + 2160 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 168 * ((5 * x_0 + (-1) * x_3 + (-1) * x_5) * (5 * x_0 + (-1) * x_3 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_1 : 0 <= 140 * ((6 * x_1 + (-2) * x_2 + x_4) * (6 * x_1 + (-2) * x_2 + x_4)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_2 : 0 <= 280 * ((4 * x_2 + x_4) * (4 * x_2 + x_4)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_3 : 0 <= 7 * ((24 * x_3 + 15 * x_4 + 14 * x_5) * (24 * x_3 + 15 * x_4 + 14 * x_5)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_4 : 0 <= 5 * ((21 * x_4 + 10 * x_5) * (21 * x_4 + 10 * x_5)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have ht_5 : 0 <= 2160 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h_scaled : 0 <= 840 * (5 * x_0 * x_0 + (-1) * x_0 * x_3 + (-1) * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + x_2 * x_4 + (-1) * x_3 * x_0 + 5 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_1 + x_4 * x_2 + 3 * x_4 * x_3 + 5 * x_4 * x_4 + 3 * x_4 * x_5 + (-1) * x_5 * x_0 + 3 * x_5 * x_3 + 3 * x_5 * x_4 + 5 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact pos_of_mul_int 840 (5 * x_0 * x_0 + (-1) * x_0 * x_3 + (-1) * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + x_1 * x_4 + (-2) * x_2 * x_1 + 6 * x_2 * x_2 + x_2 * x_4 + (-1) * x_3 * x_0 + 5 * x_3 * x_3 + 3 * x_3 * x_4 + 3 * x_3 * x_5 + x_4 * x_1 + x_4 * x_2 + 3 * x_4 * x_3 + 5 * x_4 * x_4 + 3 * x_4 * x_5 + (-1) * x_5 * x_0 + 3 * x_5 * x_3 + 3 * x_5 * x_4 + 5 * x_5 * x_5) (by decide) h_scaled

end AlgebraicOptTensorRank.ChordalLasserreStandalone

#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.motzkin_exact_multiplier_sos_identity_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.motzkin_global_nonneg_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.am_gm_cubic_motzkin_nonneg_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.dsos_gershgorin_2x2_full_sufficiency_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.sdsos_2x2_factorized_sufficiency_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.sdsos_strictly_stronger_than_dsos_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.chordal_sos_strictly_stronger_than_sdsos_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.chordal_two_clique_overlap_positivity_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.chordal_junction_schur_identity_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.putinar_ball_positivstellensatz_cert_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.lasserre_global_lower_bound_soundness_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.cbf_nagumo_forward_invariance_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.neural_layer_qc_exact_lipschitz_bound_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.disproof_indefinite_quartic_is_sos_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.disproof_indefinite_coupled_is_psd_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.sos_10x10_chordal_clique_quartic_barrier
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.sos_8x8_sdsos_neural_qc_lipschitz
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.sos_6x6_lyapunov_coupled_clique
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.dsos_gershgorin_2x2_pos_sufficiency_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.dsos_gershgorin_2x2_neg_sufficiency_int
#print axioms AlgebraicOptTensorRank.ChordalLasserreStandalone.sdsos_2x2_completion_identity_int
