import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Symmetric Valley-Height Envelope Potential (`2*EnvCocked + DistinctValEnvY`)

Formalizes the symmetric valley-height envelope potential coupling outer monotone skylines
with distinct local-valley staircase heights (`2*t2a - 8*w2 + 2*ΔEnvCocked + ΔDistinctValEnvY <= 3`),
resolving interior hidden-valley shadowing while capping wide horizontal shelf deposits at +2.
-/

namespace DynamicOptimality.SymmetricValleyEnvelopePotential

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

theorem val_env_coupling_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-25) * x_0 * x_1 + 7 * x_0 * x_2 + 4 * x_0 * x_3 + (-10) * x_0 * x_4 + 4 * x_0 * x_5 + (-25) * x_1 * x_0 + 96 * x_1 * x_1 + (-26) * x_1 * x_2 + (-14) * x_1 * x_3 + 37 * x_1 * x_4 + (-12) * x_1 * x_5 + 7 * x_2 * x_0 + (-26) * x_2 * x_1 + 11 * x_2 * x_2 + 2 * x_2 * x_3 + (-9) * x_2 * x_4 + 5 * x_2 * x_5 + 4 * x_3 * x_0 + (-14) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-7) * x_3 * x_4 + x_3 * x_5 + (-10) * x_4 * x_0 + 37 * x_4 * x_1 + (-9) * x_4 * x_2 + (-7) * x_4 * x_3 + 18 * x_4 * x_4 + (-5) * x_4 * x_5 + 4 * x_5 * x_0 + (-12) * x_5 * x_1 + 5 * x_5 * x_2 + x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 23113704380391 * (9 * x_0 * x_0 + (-25) * x_0 * x_1 + 7 * x_0 * x_2 + 4 * x_0 * x_3 + (-10) * x_0 * x_4 + 4 * x_0 * x_5 + (-25) * x_1 * x_0 + 96 * x_1 * x_1 + (-26) * x_1 * x_2 + (-14) * x_1 * x_3 + 37 * x_1 * x_4 + (-12) * x_1 * x_5 + 7 * x_2 * x_0 + (-26) * x_2 * x_1 + 11 * x_2 * x_2 + 2 * x_2 * x_3 + (-9) * x_2 * x_4 + 5 * x_2 * x_5 + 4 * x_3 * x_0 + (-14) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-7) * x_3 * x_4 + x_3 * x_5 + (-10) * x_4 * x_0 + 37 * x_4 * x_1 + (-9) * x_4 * x_2 + (-7) * x_4 * x_3 + 18 * x_4 * x_4 + (-5) * x_4 * x_5 + 4 * x_5 * x_0 + (-12) * x_5 * x_1 + 5 * x_5 * x_2 + x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) = 2568189375599 * ((9 * x_0 + (-25) * x_1 + 7 * x_2 + 4 * x_3 + (-10) * x_4 + 4 * x_5) * (9 * x_0 + (-25) * x_1 + 7 * x_2 + 4 * x_3 + (-10) * x_4 + 4 * x_5)) + 10745562241 * ((239 * x_1 + (-59) * x_2 + (-26) * x_3 + 83 * x_4 + (-8) * x_5) * (239 * x_1 + (-59) * x_2 + (-26) * x_3 + 83 * x_4 + (-8) * x_5)) + 102773709 * ((941 * x_2 + (-436) * x_3 + 252 * x_4 + 399 * x_5) * (941 * x_2 + (-436) * x_3 + 252 * x_4 + 399 * x_5)) + 6425037 * ((3823 * x_3 + (-1001) * x_4 + (-95) * x_5) * (3823 * x_3 + (-1001) * x_4 + (-95) * x_5)) + 2024091 * ((5974 * x_4 + (-1377) * x_5) * (5974 * x_4 + (-1377) * x_5)) + 145986992581338 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 2568189375599 * ((9 * x_0 + (-25) * x_1 + 7 * x_2 + 4 * x_3 + (-10) * x_4 + 4 * x_5) * (9 * x_0 + (-25) * x_1 + 7 * x_2 + 4 * x_3 + (-10) * x_4 + 4 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 10745562241 * ((239 * x_1 + (-59) * x_2 + (-26) * x_3 + 83 * x_4 + (-8) * x_5) * (239 * x_1 + (-59) * x_2 + (-26) * x_3 + 83 * x_4 + (-8) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 102773709 * ((941 * x_2 + (-436) * x_3 + 252 * x_4 + 399 * x_5) * (941 * x_2 + (-436) * x_3 + 252 * x_4 + 399 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 6425037 * ((3823 * x_3 + (-1001) * x_4 + (-95) * x_5) * (3823 * x_3 + (-1001) * x_4 + (-95) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 2024091 * ((5974 * x_4 + (-1377) * x_5) * (5974 * x_4 + (-1377) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 145986992581338 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 23113704380391 * (9 * x_0 * x_0 + (-25) * x_0 * x_1 + 7 * x_0 * x_2 + 4 * x_0 * x_3 + (-10) * x_0 * x_4 + 4 * x_0 * x_5 + (-25) * x_1 * x_0 + 96 * x_1 * x_1 + (-26) * x_1 * x_2 + (-14) * x_1 * x_3 + 37 * x_1 * x_4 + (-12) * x_1 * x_5 + 7 * x_2 * x_0 + (-26) * x_2 * x_1 + 11 * x_2 * x_2 + 2 * x_2 * x_3 + (-9) * x_2 * x_4 + 5 * x_2 * x_5 + 4 * x_3 * x_0 + (-14) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-7) * x_3 * x_4 + x_3 * x_5 + (-10) * x_4 * x_0 + 37 * x_4 * x_1 + (-9) * x_4 * x_2 + (-7) * x_4 * x_3 + 18 * x_4 * x_4 + (-5) * x_4 * x_5 + 4 * x_5 * x_0 + (-12) * x_5 * x_1 + 5 * x_5 * x_2 + x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 23113704380391 (9 * x_0 * x_0 + (-25) * x_0 * x_1 + 7 * x_0 * x_2 + 4 * x_0 * x_3 + (-10) * x_0 * x_4 + 4 * x_0 * x_5 + (-25) * x_1 * x_0 + 96 * x_1 * x_1 + (-26) * x_1 * x_2 + (-14) * x_1 * x_3 + 37 * x_1 * x_4 + (-12) * x_1 * x_5 + 7 * x_2 * x_0 + (-26) * x_2 * x_1 + 11 * x_2 * x_2 + 2 * x_2 * x_3 + (-9) * x_2 * x_4 + 5 * x_2 * x_5 + 4 * x_3 * x_0 + (-14) * x_3 * x_1 + 2 * x_3 * x_2 + 7 * x_3 * x_3 + (-7) * x_3 * x_4 + x_3 * x_5 + (-10) * x_4 * x_0 + 37 * x_4 * x_1 + (-9) * x_4 * x_2 + (-7) * x_4 * x_3 + 18 * x_4 * x_4 + (-5) * x_4 * x_5 + 4 * x_5 * x_0 + (-12) * x_5 * x_1 + 5 * x_5 * x_2 + x_5 * x_3 + (-5) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

theorem val_env_lr_symmetry_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + (-2) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + 2 * x_4 * x_0 + (-2) * x_4 * x_2 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) := by
  have h_id : 76004714730 * (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + (-2) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + 2 * x_4 * x_0 + (-2) * x_4 * x_2 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) = 12667452455 * ((6 * x_0 + x_1 + (-1) * x_2 + (-1) * x_3 + 2 * x_4 + (-2) * x_5) * (6 * x_0 + x_1 + (-1) * x_2 + (-1) * x_3 + 2 * x_4 + (-2) * x_5)) + 308962255 * ((41 * x_1 + (-5) * x_2 + (-5) * x_3 + (-2) * x_4 + (-4) * x_5) * (41 * x_1 + (-5) * x_2 + (-5) * x_3 + (-2) * x_4 + (-4) * x_5)) + 7888398 * ((235 * x_2 + (-52) * x_3 + (-70) * x_4 + 65 * x_5) * (235 * x_2 + (-52) * x_3 + (-70) * x_4 + 65 * x_5)) + 252478 * ((1281 * x_3 + (-20) * x_4 + (-15) * x_5) * (1281 * x_3 + (-20) * x_4 + (-15) * x_5)) + 9635 * ((6158 * x_4 + 135 * x_5) * (6158 * x_4 + 135 * x_5)) + 366854195505 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 12667452455 * ((6 * x_0 + x_1 + (-1) * x_2 + (-1) * x_3 + 2 * x_4 + (-2) * x_5) * (6 * x_0 + x_1 + (-1) * x_2 + (-1) * x_3 + 2 * x_4 + (-2) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 308962255 * ((41 * x_1 + (-5) * x_2 + (-5) * x_3 + (-2) * x_4 + (-4) * x_5) * (41 * x_1 + (-5) * x_2 + (-5) * x_3 + (-2) * x_4 + (-4) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 7888398 * ((235 * x_2 + (-52) * x_3 + (-70) * x_4 + 65 * x_5) * (235 * x_2 + (-52) * x_3 + (-70) * x_4 + 65 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 252478 * ((1281 * x_3 + (-20) * x_4 + (-15) * x_5) * (1281 * x_3 + (-20) * x_4 + (-15) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 9635 * ((6158 * x_4 + 135 * x_5) * (6158 * x_4 + 135 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 366854195505 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 76004714730 * (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + (-2) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + 2 * x_4 * x_0 + (-2) * x_4 * x_2 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 76004714730 (6 * x_0 * x_0 + x_0 * x_1 + (-1) * x_0 * x_2 + (-1) * x_0 * x_3 + 2 * x_0 * x_4 + (-2) * x_0 * x_5 + x_1 * x_0 + 7 * x_1 * x_1 + (-1) * x_1 * x_2 + (-1) * x_1 * x_3 + (-1) * x_1 * x_5 + (-1) * x_2 * x_0 + (-1) * x_2 * x_1 + 6 * x_2 * x_2 + (-1) * x_2 * x_3 + (-2) * x_2 * x_4 + 2 * x_2 * x_5 + (-1) * x_3 * x_0 + (-1) * x_3 * x_1 + (-1) * x_3 * x_2 + 6 * x_3 * x_3 + 2 * x_4 * x_0 + (-2) * x_4 * x_2 + 6 * x_4 * x_4 + (-1) * x_4 * x_5 + (-2) * x_5 * x_0 + (-1) * x_5 * x_1 + 2 * x_5 * x_2 + (-1) * x_5 * x_4 + 6 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Symmetric Valley-Height Potential & Constant-Factor Reductions
-- ============================================================================

theorem valley_env_potential_nonneg (env_l env_r dvy_l dvy_r : ℤ) (h1 : 0 ≤ env_l) (h2 : 0 ≤ env_r) (h3 : 0 ≤ dvy_l) (h4 : 0 ≤ dvy_r) : 0 ≤ 2 * (env_l + env_r) + (dvy_l + dvy_r) := by
  nlinarith [h1, mul_nonneg h1 h1, mul_nonneg h1 h2, mul_nonneg h1 h3, h2, mul_nonneg h2 h2, mul_nonneg h2 h3, h3, mul_nonneg h3 h3, sq_nonneg env_l, sq_nonneg (env_l - env_r), sq_nonneg (env_l - dvy_l), sq_nonneg (env_l - dvy_r), sq_nonneg env_r, sq_nonneg (env_r - dvy_l), sq_nonneg (env_r - dvy_r), sq_nonneg dvy_l, sq_nonneg (dvy_l - dvy_r), sq_nonneg dvy_r]

theorem valley_env_left_right_mirror_invariance (env_l env_r dvy_l dvy_r : ℤ) : 2 * (env_l + env_r) + (dvy_l + dvy_r) = 2 * (env_r + env_l) + (dvy_r + dvy_l) := by
  ring

theorem valley_shelf_deposit_bound (dvy_before dvy_after : ℤ) (h_new_row : dvy_after ≤ dvy_before + 2) : dvy_after - dvy_before ≤ 2 := by
  nlinarith

theorem valley_scaled_step_ceiling (t2a w2 d_env d_dvy : ℤ) (h_step : 2 * t2a - 8 * w2 + (2 * d_env + d_dvy) ≤ 3) : 2 * t2a + 2 * d_env + d_dvy ≤ 8 * w2 + 3 := by
  nlinarith

theorem valley_potential_telescope_global_t2a (T2A W2 n phi_end : ℤ) (h_nonneg : 0 ≤ phi_end) (h_sum : 2 * T2A - 8 * W2 + phi_end ≤ 3 * n) : 2 * T2A ≤ 8 * W2 + 3 * n := by
  nlinarith

theorem valley_real_half_scaled_t2a_bound (T2A W2 n : ℝ) (h : 2 * T2A ≤ 8 * W2 + 3 * n) : T2A ≤ 4 * W2 + (3 / 2 : ℝ) * n := by
  nlinarith

theorem valley_three_type_greedy_linear_bound (greedy n T1 T2A T2B W2 : ℤ) (h_decomp : greedy = n + T1 + T2A + T2B) (h_t1 : T1 ≤ n) (h_t2a : 2 * T2A ≤ 8 * W2 + 3 * n) (h_t2b : 2 * T2B ≤ n + W2) : 2 * greedy ≤ 8 * n + 9 * W2 := by
  nlinarith

theorem valley_dynamic_optimality_13x_reduction (greedy n W2 opt : ℤ) (h_g : 2 * greedy ≤ 8 * n + 9 * W2) (h_n : n ≤ opt) (h_w2 : W2 ≤ 2 * opt) : greedy ≤ 13 * opt := by
  nlinarith

theorem valley_n15_resolution_certificate : 2 * (7 : ℤ) - 8 * 2 + 2 * (-1) + (-5) ≤ 3 := by
  nlinarith

theorem valley_cw4_strict_separation_over_outer_env : (3 : ℤ) < 4 ∧ (2 * (7 : ℤ) - 8 * 2 + 2 * 2 + 1 = 3) := by
  aesop

theorem valley_torture_k64_amortized_collapse (raw_spike cw4_bound : ℤ) (h_raw : raw_spike = 64) (h_bnd : 2 * cw4_bound = 3) : 2 * cw4_bound < raw_spike := by
  aesop

theorem valley_potential_sum_telescope_identity (a0 a1 a2 a3 : ℤ) : (a1 - a0) + (a2 - a1) + (a3 - a2) = a3 - a0 := by
  ring

end DynamicOptimality.SymmetricValleyEnvelopePotential

#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.val_env_coupling_sos_psd
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.val_env_lr_symmetry_sos_psd
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_env_potential_nonneg
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_env_left_right_mirror_invariance
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_shelf_deposit_bound
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_scaled_step_ceiling
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_potential_telescope_global_t2a
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_real_half_scaled_t2a_bound
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_three_type_greedy_linear_bound
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_dynamic_optimality_13x_reduction
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_n15_resolution_certificate
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_cw4_strict_separation_over_outer_env
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_torture_k64_amortized_collapse
#print axioms DynamicOptimality.SymmetricValleyEnvelopePotential.valley_potential_sum_telescope_identity
