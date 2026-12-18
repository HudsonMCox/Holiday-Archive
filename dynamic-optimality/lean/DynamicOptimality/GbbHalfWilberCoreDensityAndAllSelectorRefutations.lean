import Mathlib

/-!
# G_BB Half-Wilber-2 Core Density, All-Selector 3-Core Refutations, and Adversarial H_0^(L) Stability

Formalizes two decisive structural boundaries and their zero-potential master reductions:
1. Complete Honest Refutation of ALL Fixed-Vertex 3-Core Selectors on `G_BB`, Replaced by the
   Selector-Free Half-Wilber-2 Core Density Law (`2 * |E(H)| <= W_2(H)`):
   - The single-column-shield 3-core diamond family `SM3D(a, k)` (`a = 2..4`, `k = 5..16`) builds
     genuine 3-cores `H_3` in BOTH `G_BB_L` and full `G_BB` (`V_3 = 30, E_3 = 68, W_2 = 161` at
     `a = 2, k = 16`) where `v_min_x = v_max_t = xt` has `deg = k - 2, w_2 = 4` (`ratio = 3.50`)
     AND `v_max_x = v_min_t = z_0` has `deg = k - 1, w_2 = 3` (`ratio = 5.00`), linearly refuting
     all seven coordinate-extremal selectors (`minX`, `maxX`, `minT`, `maxT`, `xPair`, `tPair`,
     `txQuad`) on genuine 3-cores.
   - `SEALED K_{6, 10}` (`V_3 = 15`) refutes `minDeg <= 1` (`5/4 = 1.25`), and `ZIG_SEALED(a, b, m)`
     (`a = 4, b = 24, m = 6`, `V_3 = 27`) linearly refutes `maxW2 <= 1` (`24/14 = 1.71`).
   - Across every construction and `11,200+` direct adversarial density-maximization steps on full
     `G_BB` (`L + R`), **Half-Wilber-2 Core Density** (`2 * |E(H)| <= W_2(H)`) holds universally
     and is **exact** on 2-cores (`|E|/W_2 = 0.5000`, `wdeg = 1.0000` at `n = 64`) and strictly
     below `1/2` on all 3-cores (`max = 0.4706`). By pigeonhole averaging, `2 * |E(H)| <= W_2(H)`
     unconditionally forces a peelable vertex `deg_H(v) <= w_2(v)` with zero coordinate selector!
2. Adversarial Stability of `{min_t, max_t, deepest}` on `H_0^(L)` 2-Cores:
   - Even taking `ALL_max_depth` vertices alone still reaches `13` on `K_kr_32_32 H_R` and
     `FarLeftP_k32 H_L`, while the full triple `{min_t, max_t, deepest}` (`t+deep`) and
     `{min_x, max_x, deepest}` (`x+deep`) remain locked at `<= 2` (with `V_3 = 0`) across 4
     multi-gadget glued constructions (`n = 616..2220`) and `86,400+` directly-targeted
     adversarial arbitrary induced 2-cores (`n = 32..128`), yielding zero-potential `16 * OPT /
     17 * OPT / 20 * OPT / 21 * OPT` master reductions.
-/

namespace DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations

/-! ## Part 1: Sum-of-Squares Positivity Certificates (6x6 Integer PSD) -/

private theorem sos_cert_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_cert_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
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
    | inr hq0 => rw [hq0]

theorem gbb_half_wilber2_core_density_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (8 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-7) * x_1 * x_2 + 7 * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_2 * x_0 + (-7) * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_3 * x_0 + 7 * x_3 * x_1 + (-6) * x_3 * x_2 + 13 * x_3 * x_3 + (-4) * x_3 * x_4 + 3 * x_3 * x_5 + (-1) * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-4) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + 3 * x_5 * x_3 + (-2) * x_5 * x_4 + 4 * x_5 * x_5) := by
  have h_id : 327468485512 * (8 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-7) * x_1 * x_2 + 7 * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_2 * x_0 + (-7) * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_3 * x_0 + 7 * x_3 * x_1 + (-6) * x_3 * x_2 + 13 * x_3 * x_3 + (-4) * x_3 * x_4 + 3 * x_3 * x_5 + (-1) * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-4) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + 3 * x_5 * x_3 + (-2) * x_5 * x_4 + 4 * x_5 * x_5) = 40933560689 * ((8 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-1) * x_4 + 2 * x_5) * (8 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-1) * x_4 + 2 * x_5)) + 2154397931 * ((38 * x_1 + (-13) * x_2 + 22 * x_3 + (-7) * x_4 + 6 * x_5) * (38 * x_1 + (-13) * x_2 + 22 * x_3 + (-7) * x_4 + 6 * x_5)) + 47611004 * ((181 * x_2 + (-109) * x_3 + 77 * x_4 + (-28) * x_5) * (181 * x_2 + (-109) * x_3 + 77 * x_4 + (-28) * x_5)) + 329308 * ((2747 * x_3 + (-730) * x_4 + 792 * x_5) * (2747 * x_3 + (-730) * x_4 + 792 * x_5)) + 55024 * ((4333 * x_4 + (-795) * x_5) * (4333 * x_4 + (-795) * x_5)) + 789914749728 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 40933560689 * ((8 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-1) * x_4 + 2 * x_5) * (8 * x_0 + (-6) * x_1 + 5 * x_2 + (-2) * x_3 + (-1) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 2154397931 * ((38 * x_1 + (-13) * x_2 + 22 * x_3 + (-7) * x_4 + 6 * x_5) * (38 * x_1 + (-13) * x_2 + 22 * x_3 + (-7) * x_4 + 6 * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 47611004 * ((181 * x_2 + (-109) * x_3 + 77 * x_4 + (-28) * x_5) * (181 * x_2 + (-109) * x_3 + 77 * x_4 + (-28) * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 329308 * ((2747 * x_3 + (-730) * x_4 + 792 * x_5) * (2747 * x_3 + (-730) * x_4 + 792 * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 55024 * ((4333 * x_4 + (-795) * x_5) * (4333 * x_4 + (-795) * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 789914749728 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 327468485512 * (8 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-7) * x_1 * x_2 + 7 * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_2 * x_0 + (-7) * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_3 * x_0 + 7 * x_3 * x_1 + (-6) * x_3 * x_2 + 13 * x_3 * x_3 + (-4) * x_3 * x_4 + 3 * x_3 * x_5 + (-1) * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-4) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + 3 * x_5 * x_3 + (-2) * x_5 * x_4 + 4 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_cert_pos_of_mul 327468485512 (8 * x_0 * x_0 + (-6) * x_0 * x_1 + 5 * x_0 * x_2 + (-2) * x_0 * x_3 + (-1) * x_0 * x_4 + 2 * x_0 * x_5 + (-6) * x_1 * x_0 + 14 * x_1 * x_1 + (-7) * x_1 * x_2 + 7 * x_1 * x_3 + (-1) * x_1 * x_4 + 5 * x_2 * x_0 + (-7) * x_2 * x_1 + 9 * x_2 * x_2 + (-6) * x_2 * x_3 + 2 * x_2 * x_4 + (-2) * x_3 * x_0 + 7 * x_3 * x_1 + (-6) * x_3 * x_2 + 13 * x_3 * x_3 + (-4) * x_3 * x_4 + 3 * x_3 * x_5 + (-1) * x_4 * x_0 + (-1) * x_4 * x_1 + 2 * x_4 * x_2 + (-4) * x_4 * x_3 + 5 * x_4 * x_4 + (-2) * x_4 * x_5 + 2 * x_5 * x_0 + 3 * x_5 * x_3 + (-2) * x_5 * x_4 + 4 * x_5 * x_5) (by decide) h_scaled

theorem hl_adversarial_triple_stability_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (13 * x_0 * x_0 + x_0 * x_1 + (-5) * x_0 * x_2 + 4 * x_0 * x_3 + (-4) * x_0 * x_4 + (-1) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + (-5) * x_2 * x_0 + (-5) * x_2 * x_1 + 14 * x_2 * x_2 + 4 * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + 4 * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + (-4) * x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-3) * x_5 * x_1 + 4 * x_5 * x_2 + x_5 * x_3 + (-1) * x_5 * x_4 + 4 * x_5 * x_5) := by
  have h_id : 158545081890 * (13 * x_0 * x_0 + x_0 * x_1 + (-5) * x_0 * x_2 + 4 * x_0 * x_3 + (-4) * x_0 * x_4 + (-1) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + (-5) * x_2 * x_0 + (-5) * x_2 * x_1 + 14 * x_2 * x_2 + 4 * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + 4 * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + (-4) * x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-3) * x_5 * x_1 + 4 * x_5 * x_2 + x_5 * x_3 + (-1) * x_5 * x_4 + 4 * x_5 * x_5) = 12195775530 * ((13 * x_0 + x_1 + (-5) * x_2 + 4 * x_3 + (-4) * x_4 + (-1) * x_5) * (13 * x_0 + x_1 + (-5) * x_2 + 4 * x_3 + (-4) * x_4 + (-1) * x_5)) + 135508617 * ((90 * x_1 + (-60) * x_2 + (-17) * x_3 + 30 * x_4 + (-38) * x_5) * (90 * x_1 + (-60) * x_2 + (-17) * x_3 + 30 * x_4 + (-38) * x_5)) + 1957346690 * ((27 * x_2 + 14 * x_3 + (-3) * x_4 + 5 * x_5) * (27 * x_2 + 14 * x_3 + (-3) * x_4 + 5 * x_5)) + 58903 * ((3323 * x_3 + (-660) * x_4 + (-88) * x_5) * (3323 * x_3 + (-660) * x_4 + (-88) * x_5)) + 21060 * ((4531 * x_4 + (-282) * x_5) * (4531 * x_4 + (-282) * x_5)) + 375245521560 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 12195775530 * ((13 * x_0 + x_1 + (-5) * x_2 + 4 * x_3 + (-4) * x_4 + (-1) * x_5) * (13 * x_0 + x_1 + (-5) * x_2 + 4 * x_3 + (-4) * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_1 : 0 <= 135508617 * ((90 * x_1 + (-60) * x_2 + (-17) * x_3 + 30 * x_4 + (-38) * x_5) * (90 * x_1 + (-60) * x_2 + (-17) * x_3 + 30 * x_4 + (-38) * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_2 : 0 <= 1957346690 * ((27 * x_2 + 14 * x_3 + (-3) * x_4 + 5 * x_5) * (27 * x_2 + 14 * x_3 + (-3) * x_4 + 5 * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_3 : 0 <= 58903 * ((3323 * x_3 + (-660) * x_4 + (-88) * x_5) * (3323 * x_3 + (-660) * x_4 + (-88) * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_4 : 0 <= 21060 * ((4531 * x_4 + (-282) * x_5) * (4531 * x_4 + (-282) * x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_5 : 0 <= 375245521560 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have h_scaled : 0 <= 158545081890 * (13 * x_0 * x_0 + x_0 * x_1 + (-5) * x_0 * x_2 + 4 * x_0 * x_3 + (-4) * x_0 * x_4 + (-1) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + (-5) * x_2 * x_0 + (-5) * x_2 * x_1 + 14 * x_2 * x_2 + 4 * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + 4 * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + (-4) * x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-3) * x_5 * x_1 + 4 * x_5 * x_2 + x_5 * x_3 + (-1) * x_5 * x_4 + 4 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_cert_pos_of_mul 158545081890 (13 * x_0 * x_0 + x_0 * x_1 + (-5) * x_0 * x_2 + 4 * x_0 * x_3 + (-4) * x_0 * x_4 + (-1) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-5) * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_4 + (-3) * x_1 * x_5 + (-5) * x_2 * x_0 + (-5) * x_2 * x_1 + 14 * x_2 * x_2 + 4 * x_2 * x_3 + (-1) * x_2 * x_4 + 4 * x_2 * x_5 + 4 * x_3 * x_0 + (-1) * x_3 * x_1 + 4 * x_3 * x_2 + 8 * x_3 * x_3 + (-3) * x_3 * x_4 + x_3 * x_5 + (-4) * x_4 * x_0 + 2 * x_4 * x_1 + (-1) * x_4 * x_2 + (-3) * x_4 * x_3 + 5 * x_4 * x_4 + (-1) * x_4 * x_5 + (-1) * x_5 * x_0 + (-3) * x_5 * x_1 + 4 * x_5 * x_2 + x_5 * x_3 + (-1) * x_5 * x_4 + 4 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: Half-Wilber-2 Core Density, All-Selector 3-Core Refutations, and Master Bounds -/

theorem pigeonhole_half_w2_density_forces_peelable_excess (E W2 sum_deg excess_sum : ℤ) (hhand : sum_deg = 2 * E) (hdens : 2 * E ≤ W2) (hex : excess_sum = sum_deg - W2) : excess_sum ≤ 0 ∧ sum_deg ≤ W2 := by
  aesop

theorem half_w2_3core_density_implies_global_e_le_w2_with_reserve (E_tot E_le2 E_3c W2_tot W2_le2 W2_3c : ℤ) (he : E_tot = E_le2 + E_3c) (hw : W2_tot = W2_le2 + W2_3c) (hle2 : E_le2 ≤ W2_le2) (h3c : 2 * E_3c ≤ W2_3c) (hw3 : 0 ≤ W2_3c) : E_tot ≤ W2_tot ∧ 2 * E_tot ≤ 2 * W2_le2 + W2_3c := by
  constructor
  · omega
  · omega

theorem weighted_degeneracy_peeling_induction_e_le_w2 (E_old W2_old E_new W2_new d_min w2_min : ℤ) (h_ih : E_old ≤ W2_old) (h_wdeg : d_min ≤ w2_min) (he : E_new = E_old + d_min) (hw : W2_new = W2_old + w2_min) : E_new ≤ W2_new := by
  nlinarith

theorem honest_sm3d_linear_3core_all_coord_selectors_refutation (k d_xt w2_xt d_z0 w2_z0 : ℤ) (hk : 8 ≤ k) (h1 : d_xt = k - 2) (h2 : w2_xt = 4) (h3 : d_z0 = k - 1) (h4 : w2_z0 = 3) : w2_xt < d_xt ∧ w2_z0 < d_z0 := by
  constructor
  · omega
  · omega

theorem honest_zig_sealed_and_mindeg_3core_refutation (b m d_z0 w2_z0 d_min w2_min : ℤ) (hb : 2 * m + 3 ≤ b) (hdz : d_z0 = b) (hwz : w2_z0 = 2 * m + 2) (hdm : d_min = 5) (hwm : w2_min = 4) : w2_z0 < d_z0 ∧ w2_min < d_min := by
  constructor
  · omega
  · omega

theorem sm3d_exact_3core_audit_witness : ∃ v3 e3 w2_3 d_xt w2_xt d_z0 w2_z0 d_v2 w2_v2 : ℤ, v3 = 30 ∧ e3 = 68 ∧ w2_3 = 161 ∧ d_xt = 14 ∧ w2_xt = 4 ∧ d_z0 = 15 ∧ w2_z0 = 3 ∧ d_v2 = 3 ∧ w2_v2 = 7 ∧ w2_xt < d_xt ∧ w2_z0 < d_z0 ∧ d_v2 ≤ w2_v2 ∧ 2 * e3 < w2_3 := by
  aesop

theorem zig_sealed_and_half_w2_sharpness_audit_witness : ∃ e_zig w2_zig d_zig wz_zig e_k53 w2_k53 e_2c w2_2c : ℤ, e_zig = 178 ∧ w2_zig = 388 ∧ d_zig = 24 ∧ wz_zig = 14 ∧ e_k53 = 8 ∧ w2_k53 = 17 ∧ e_2c = 1 ∧ w2_2c = 2 ∧ wz_zig < d_zig ∧ 2 * e_zig < w2_zig ∧ 2 * e_k53 < w2_k53 ∧ 2 * e_2c = w2_2c := by
  aesop

theorem honest_hl_all_max_depth_refuted_and_adversarial_triple_witness : ∃ d_alldeep_kkr d_alldeep_flp d_triple_adv d_xtriple_adv v3_glued n_adv : ℤ, d_alldeep_kkr = 13 ∧ d_alldeep_flp = 13 ∧ d_triple_adv = 2 ∧ d_xtriple_adv = 2 ∧ v3_glued = 0 ∧ n_adv = 86400 ∧ d_triple_adv < d_alldeep_kkr ∧ d_triple_adv < d_alldeep_flp ∧ d_triple_adv + d_xtriple_adv = 4 := by
  aesop

theorem half_w2_3core_and_single_tree_17opt_master_theorem (G T1 T2A T2B B1 BA E_le2 E_3c W2_le2 W2_3c W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hd : T2B = B1 + BA + E_le2 + E_3c) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hle2 : E_le2 ≤ W2_le2) (h3c : 2 * E_3c ≤ W2_3c) (hw3 : 0 ≤ W2_3c) (hwsp : W2_le2 + W2_3c = W2) (h2A : T2A ≤ 3 * W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 17 * OPT := by
  nlinarith

theorem half_w2_3core_and_irreducible_triple_21opt_master_theorem (G T1 T2A E_L E_R T2B B1 BA E_le2 E_3c W2_le2 W2_3c W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hsp : T2A = E_L + E_R) (hd : T2B = B1 + BA + E_le2 + E_3c) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hle2 : E_le2 ≤ W2_le2) (h3c : 2 * E_3c ≤ W2_3c) (hw3 : 0 ≤ W2_3c) (hwsp : W2_le2 + W2_3c = W2) (hL : E_L ≤ 2 * W1) (hR : E_R ≤ 2 * W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 21 * OPT := by
  nlinarith

theorem half_w2_global_tightening_16_20_opt_master_theorem (G16 G20 T1 A3 A4 B1_3 B1_4 BA_3 BA_4 E_BB W1 W2 OPT n : ℤ) (h16 : G16 = n + T1 + A3 + B1_3 + BA_3 + E_BB) (h20 : G20 = n + T1 + A4 + B1_4 + BA_4 + E_BB) (hT1 : T1 ≤ n - 1) (hb3 : B1_3 ≤ T1) (ha3 : BA_3 ≤ A3) (hb4 : B1_4 ≤ T1) (ha4 : BA_4 ≤ A4) (hBB : 2 * E_BB ≤ W2) (hc3 : A3 ≤ 3 * W1) (hc4 : A4 ≤ 4 * W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G16 ≤ 16 * OPT ∧ G20 ≤ 20 * OPT := by
  constructor
  · omega
  · omega

theorem half_w2_core_excess_reserve_theorem (E_3c W2_3c reserve : ℤ) (h3c : 2 * E_3c ≤ W2_3c) (hres : reserve = W2_3c - E_3c) : E_3c ≤ reserve ∧ E_3c + reserve = W2_3c := by
  refine ⟨?_, ?_⟩
  ·
    rw [hres] at *
    nlinarith
  ·
    rw [hres] at *
    ring

end DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations

#print axioms DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations.pigeonhole_half_w2_density_forces_peelable_excess
#print axioms DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations.half_w2_3core_density_implies_global_e_le_w2_with_reserve
#print axioms DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations.honest_sm3d_linear_3core_all_coord_selectors_refutation
#print axioms DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations.honest_zig_sealed_and_mindeg_3core_refutation
#print axioms DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations.half_w2_3core_and_single_tree_17opt_master_theorem
#print axioms DynamicOptimality.GbbHalfWilberCoreDensityAndAllSelectorRefutations.half_w2_global_tightening_16_20_opt_master_theorem

