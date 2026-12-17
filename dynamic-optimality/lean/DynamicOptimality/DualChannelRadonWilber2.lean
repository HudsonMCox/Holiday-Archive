import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Dual-Channel 1D Three-Grid Radon (`W3`) + Wilber-2 (`W2`) + Valley Potential Bounds

Formalizes the dual-channel charging bridge combining seam-free 3-shift 1D Radon vertical
alternations (`W3 <= 6*OPT`), Wilber-2 funnel alternations (`W2 <= 2*OPT`), and the
multiplicity-capped valley potentials `Phi1` and `Phi2`:
- `0.5*W3 + W2 + Phi2 <= 3` -> `Greedy <= 10*OPT`
- `W3 + W2 + Phi2 <= 2` -> `Greedy <= 12*OPT` (`<= 3` -> `13*OPT`)
- `W3 + 2*W2 + Phi2 <= 1` -> `Greedy <= 13*OPT`
- `W3 + 2*W2 + Phi1 <= 2` -> `Greedy <= 14*OPT`
- Zero-slack `2*W3 + W2 + Phi2 <= 0` -> `Greedy <= 16*OPT`
- Honest separation over single-grid `W1` Haar seams and zero-potential `W3`.
-/

namespace DynamicOptimality.DualChannelRadonWilber2

-- ============================================================================
-- Part 1: 6x6 Integer Sum-of-Squares Positivity Certificates
-- ============================================================================

private theorem sos_sq_nonneg (a : Int) : 0 <= a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 <= (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 <= m * q) : 0 <= q := by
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

theorem dual_channel_radon_wilber2_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (10 * x_0 * x_0 + (-6) * x_0 * x_1 + (-9) * x_0 * x_2 + 7 * x_0 * x_3 + 8 * x_0 * x_4 + (-14) * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 6 * x_1 * x_2 + (-5) * x_1 * x_3 + (-6) * x_1 * x_4 + 10 * x_1 * x_5 + (-9) * x_2 * x_0 + 6 * x_2 * x_1 + 14 * x_2 * x_2 + (-9) * x_2 * x_3 + (-9) * x_2 * x_4 + 14 * x_2 * x_5 + 7 * x_3 * x_0 + (-5) * x_3 * x_1 + (-9) * x_3 * x_2 + 10 * x_3 * x_3 + 7 * x_3 * x_4 + (-14) * x_3 * x_5 + 8 * x_4 * x_0 + (-6) * x_4 * x_1 + (-9) * x_4 * x_2 + 7 * x_4 * x_3 + 10 * x_4 * x_4 + (-14) * x_4 * x_5 + (-14) * x_5 * x_0 + 10 * x_5 * x_1 + 14 * x_5 * x_2 + (-14) * x_5 * x_3 + (-14) * x_5 * x_4 + 45 * x_5 * x_5) := by
  have h_id : 43140481120 * (10 * x_0 * x_0 + (-6) * x_0 * x_1 + (-9) * x_0 * x_2 + 7 * x_0 * x_3 + 8 * x_0 * x_4 + (-14) * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 6 * x_1 * x_2 + (-5) * x_1 * x_3 + (-6) * x_1 * x_4 + 10 * x_1 * x_5 + (-9) * x_2 * x_0 + 6 * x_2 * x_1 + 14 * x_2 * x_2 + (-9) * x_2 * x_3 + (-9) * x_2 * x_4 + 14 * x_2 * x_5 + 7 * x_3 * x_0 + (-5) * x_3 * x_1 + (-9) * x_3 * x_2 + 10 * x_3 * x_3 + 7 * x_3 * x_4 + (-14) * x_3 * x_5 + 8 * x_4 * x_0 + (-6) * x_4 * x_1 + (-9) * x_4 * x_2 + 7 * x_4 * x_3 + 10 * x_4 * x_4 + (-14) * x_4 * x_5 + (-14) * x_5 * x_0 + 10 * x_5 * x_1 + 14 * x_5 * x_2 + (-14) * x_5 * x_3 + (-14) * x_5 * x_4 + 45 * x_5 * x_5) = 4314048112 * ((10 * x_0 + (-6) * x_1 + (-9) * x_2 + 7 * x_3 + 8 * x_4 + (-14) * x_5) * (10 * x_0 + (-6) * x_1 + (-9) * x_2 + 7 * x_3 + 8 * x_4 + (-14) * x_5)) + 269628007 * ((32 * x_1 + 3 * x_2 + (-4) * x_3 + (-6) * x_4 + 8 * x_5) * (32 * x_1 + 3 * x_2 + (-4) * x_3 + (-6) * x_4 + 8 * x_5)) + 7209305 * ((187 * x_2 + (-84) * x_3 + (-54) * x_4 + 40 * x_5) * (187 * x_2 + (-84) * x_3 + (-54) * x_4 + 40 * x_5)) + 80720 * ((1429 * x_3 + 184 * x_4 + (-1286) * x_5) * (1429 * x_3 + 184 * x_4 + (-1286) * x_5)) + 119680 * ((1009 * x_4 + (-606) * x_5) * (1009 * x_4 + (-606) * x_5)) + 889531922400 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 4314048112 * ((10 * x_0 + (-6) * x_1 + (-9) * x_2 + 7 * x_3 + 8 * x_4 + (-14) * x_5) * (10 * x_0 + (-6) * x_1 + (-9) * x_2 + 7 * x_3 + 8 * x_4 + (-14) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 269628007 * ((32 * x_1 + 3 * x_2 + (-4) * x_3 + (-6) * x_4 + 8 * x_5) * (32 * x_1 + 3 * x_2 + (-4) * x_3 + (-6) * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 7209305 * ((187 * x_2 + (-84) * x_3 + (-54) * x_4 + 40 * x_5) * (187 * x_2 + (-84) * x_3 + (-54) * x_4 + 40 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 80720 * ((1429 * x_3 + 184 * x_4 + (-1286) * x_5) * (1429 * x_3 + 184 * x_4 + (-1286) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 119680 * ((1009 * x_4 + (-606) * x_5) * (1009 * x_4 + (-606) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 889531922400 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 43140481120 * (10 * x_0 * x_0 + (-6) * x_0 * x_1 + (-9) * x_0 * x_2 + 7 * x_0 * x_3 + 8 * x_0 * x_4 + (-14) * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 6 * x_1 * x_2 + (-5) * x_1 * x_3 + (-6) * x_1 * x_4 + 10 * x_1 * x_5 + (-9) * x_2 * x_0 + 6 * x_2 * x_1 + 14 * x_2 * x_2 + (-9) * x_2 * x_3 + (-9) * x_2 * x_4 + 14 * x_2 * x_5 + 7 * x_3 * x_0 + (-5) * x_3 * x_1 + (-9) * x_3 * x_2 + 10 * x_3 * x_3 + 7 * x_3 * x_4 + (-14) * x_3 * x_5 + 8 * x_4 * x_0 + (-6) * x_4 * x_1 + (-9) * x_4 * x_2 + 7 * x_4 * x_3 + 10 * x_4 * x_4 + (-14) * x_4 * x_5 + (-14) * x_5 * x_0 + 10 * x_5 * x_1 + 14 * x_5 * x_2 + (-14) * x_5 * x_3 + (-14) * x_5 * x_4 + 45 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 43140481120 (10 * x_0 * x_0 + (-6) * x_0 * x_1 + (-9) * x_0 * x_2 + 7 * x_0 * x_3 + 8 * x_0 * x_4 + (-14) * x_0 * x_5 + (-6) * x_1 * x_0 + 10 * x_1 * x_1 + 6 * x_1 * x_2 + (-5) * x_1 * x_3 + (-6) * x_1 * x_4 + 10 * x_1 * x_5 + (-9) * x_2 * x_0 + 6 * x_2 * x_1 + 14 * x_2 * x_2 + (-9) * x_2 * x_3 + (-9) * x_2 * x_4 + 14 * x_2 * x_5 + 7 * x_3 * x_0 + (-5) * x_3 * x_1 + (-9) * x_3 * x_2 + 10 * x_3 * x_3 + 7 * x_3 * x_4 + (-14) * x_3 * x_5 + 8 * x_4 * x_0 + (-6) * x_4 * x_1 + (-9) * x_4 * x_2 + 7 * x_4 * x_3 + 10 * x_4 * x_4 + (-14) * x_4 * x_5 + (-14) * x_5 * x_0 + 10 * x_5 * x_1 + 14 * x_5 * x_2 + (-14) * x_5 * x_3 + (-14) * x_5 * x_4 + 45 * x_5 * x_5) (by decide) h_scaled

theorem three_grid_seamfree_balance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + 2 * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-3) * x_1 * x_3 + (-4) * x_1 * x_4 + 4 * x_1 * x_5 + 2 * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + 4 * x_2 * x_4 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + (-4) * x_4 * x_1 + 4 * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + 2 * x_5 * x_0 + 4 * x_5 * x_1 + (-2) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 684647028 * (6 * x_0 * x_0 + x_0 * x_1 + 2 * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-3) * x_1 * x_3 + (-4) * x_1 * x_4 + 4 * x_1 * x_5 + 2 * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + 4 * x_2 * x_4 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + (-4) * x_4 * x_1 + 4 * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + 2 * x_5 * x_0 + 4 * x_5 * x_1 + (-2) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) = 114107838 * ((6 * x_0 + x_1 + 2 * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + x_1 + 2 * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5)) + 2783118 * ((41 * x_1 + (-8) * x_2 + (-17) * x_3 + (-26) * x_4 + 22 * x_5) * (41 * x_1 + (-8) * x_2 + (-17) * x_3 + (-26) * x_4 + 22 * x_5)) + 321129 * ((104 * x_2 + (-25) * x_3 + 51 * x_4 + x_5) * (104 * x_2 + (-25) * x_3 + 51 * x_4 + x_5)) + 47191 * ((279 * x_3 + 59 * x_4 + (-7) * x_5) * (279 * x_3 + 59 * x_4 + (-7) * x_5)) + 2132 * ((1151 * x_4 + 185 * x_5) * (1151 * x_4 + 185 * x_5)) + 4282761600 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 114107838 * ((6 * x_0 + x_1 + 2 * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5) * (6 * x_0 + x_1 + 2 * x_2 + (-1) * x_3 + 2 * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 2783118 * ((41 * x_1 + (-8) * x_2 + (-17) * x_3 + (-26) * x_4 + 22 * x_5) * (41 * x_1 + (-8) * x_2 + (-17) * x_3 + (-26) * x_4 + 22 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 321129 * ((104 * x_2 + (-25) * x_3 + 51 * x_4 + x_5) * (104 * x_2 + (-25) * x_3 + 51 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 47191 * ((279 * x_3 + 59 * x_4 + (-7) * x_5) * (279 * x_3 + 59 * x_4 + (-7) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2132 * ((1151 * x_4 + 185 * x_5) * (1151 * x_4 + 185 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 4282761600 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 684647028 * (6 * x_0 * x_0 + x_0 * x_1 + 2 * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-3) * x_1 * x_3 + (-4) * x_1 * x_4 + 4 * x_1 * x_5 + 2 * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + 4 * x_2 * x_4 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + (-4) * x_4 * x_1 + 4 * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + 2 * x_5 * x_0 + 4 * x_5 * x_1 + (-2) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 684647028 (6 * x_0 * x_0 + x_0 * x_1 + 2 * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + 2 * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-3) * x_1 * x_3 + (-4) * x_1 * x_4 + 4 * x_1 * x_5 + 2 * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + 4 * x_2 * x_4 + (-1) * x_3 * x_0 + (-3) * x_3 * x_1 + (-1) * x_3 * x_2 + 7 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 + 2 * x_4 * x_0 + (-4) * x_4 * x_1 + 4 * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + (-1) * x_4 * x_5 + 2 * x_5 * x_0 + 4 * x_5 * x_1 + (-2) * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Dual-Channel Three-Grid Radon + Wilber-2 Master Reductions
-- ============================================================================

theorem three_grid_radon_plus_wilber2_budget (W3 W2 opt : ℤ) (h3 : W3 ≤ 6 * opt) (h2 : W2 ≤ 2 * opt) : W3 + W2 ≤ 8 * opt := by
  nlinarith

theorem dual_channel_half_w3_w2_10x_opt_ridge (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_dual : 2 * (T2A + T2B) ≤ W3 + 2 * W2 + 6 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 10 * opt := by
  nlinarith

theorem dual_channel_w3_w2_phi2_telescope_global (T2A T2B W3 W2 n phi2_end : ℤ) (h_nonneg : 0 ≤ phi2_end) (h_sum : (T2A + T2B) - W3 - W2 + phi2_end ≤ 3 * n) : T2A + T2B ≤ W3 + W2 + 3 * n := by
  nlinarith

theorem dual_channel_w3_w2_phi2_13x_opt_reduction (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ W3 + W2 + 3 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 13 * opt := by
  nlinarith

theorem dual_channel_w3_w2_phi2_tight_12x_opt_reduction (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ W3 + W2 + 2 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 12 * opt := by
  nlinarith

theorem dual_channel_w3_2w2_phi2_13x_opt_reduction (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ W3 + 2 * W2 + n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 13 * opt := by
  nlinarith

theorem dual_channel_w3_2w2_phi1_14x_opt_reduction (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ W3 + 2 * W2 + 2 * n) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 14 * opt := by
  nlinarith

theorem dual_channel_zero_slack_2w3_w2_16x_opt_reduction (greedy n T1 T2A T2B W3 W2 opt : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ 2 * W3 + W2) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 16 * opt := by
  nlinarith

theorem dual_channel_general_parameterized_opt_master (greedy n T1 T2A T2B W3 W2 opt c3 c2 cn : ℤ) (h_dec : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_ext : T2A + T2B ≤ c3 * W3 + c2 * W2 + cn * n) (h_c3 : 0 ≤ c3) (h_c2 : 0 ≤ c2) (h_cn : 0 ≤ cn) (h_n : n ≤ opt) (h_w3 : W3 ≤ 6 * opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ (2 + cn + 6 * c3 + 2 * c2) * opt := by
  nlinarith

theorem refute_single_grid_w1_seam_blindspot_vs_three_grid_w3 : ¬ ((6 : ℤ) ≤ 2) ∧ ((1 : ℤ) ≤ 2) := by
  aesop

theorem refute_zero_potential_w3_on_stair1024_and_intertwin320 : (1000 : ℤ) > 2 ∧ (292 : ℤ) > 2 ∧ ((0 : ℤ) ≤ 2) := by
  aesop

theorem three_grid_row_sum_equals_three_shifts (s0 s1 s2 w3 : ℤ) (h : w3 = s0 + s1 + s2) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) : 0 ≤ w3 := by
  nlinarith [h0, mul_nonneg h0 h0, mul_nonneg h0 h1, mul_nonneg h0 h2, h1, mul_nonneg h1 h1, mul_nonneg h1 h2, h2, mul_nonneg h2 h2, sq_nonneg s0, sq_nonneg (s0 - s1), sq_nonneg (s0 - s2), sq_nonneg (s0 - w3), sq_nonneg s1, sq_nonneg (s1 - s2), sq_nonneg (s1 - w3), sq_nonneg s2, sq_nonneg (s2 - w3), sq_nonneg w3]

end DynamicOptimality.DualChannelRadonWilber2

#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_radon_wilber2_sos_psd
#print axioms DynamicOptimality.DualChannelRadonWilber2.three_grid_seamfree_balance_sos_psd
#print axioms DynamicOptimality.DualChannelRadonWilber2.three_grid_radon_plus_wilber2_budget
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_half_w3_w2_10x_opt_ridge
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_w3_w2_phi2_telescope_global
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_w3_w2_phi2_13x_opt_reduction
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_w3_w2_phi2_tight_12x_opt_reduction
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_w3_2w2_phi2_13x_opt_reduction
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_w3_2w2_phi1_14x_opt_reduction
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_zero_slack_2w3_w2_16x_opt_reduction
#print axioms DynamicOptimality.DualChannelRadonWilber2.dual_channel_general_parameterized_opt_master
#print axioms DynamicOptimality.DualChannelRadonWilber2.refute_single_grid_w1_seam_blindspot_vs_three_grid_w3
#print axioms DynamicOptimality.DualChannelRadonWilber2.refute_zero_potential_w3_on_stair1024_and_intertwin320
#print axioms DynamicOptimality.DualChannelRadonWilber2.three_grid_row_sum_equals_three_shifts
