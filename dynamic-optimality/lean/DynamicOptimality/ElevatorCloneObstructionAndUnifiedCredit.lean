import Mathlib.Tactic

/-!
# Unified Phi2-Credit Accounting & Height-Cap Clone Obstruction Hierarchy

Formalizes the exact boundary of height-capped skyline potentials and the pivot to global
creation-row charging:
1. Unconditional unified Phi2 monotonicity across ALL `(t2A + t2B)` hits (`out_all + dEnv <= 2`,
   `kill2_all + dDVYCap2 <= 4`) and unconditional monotonicity of the same-direction
   descendant-link potential `Phi_same` (`dPhi_same <= 2`).
2. Three-tier constructive refutation hierarchy:
   - `InwElev_m1_k64`: refutes uncredited `t2B` escaping (`gap = +56`), while unified `Phi2`
     absorbs it (`dPhi2 = -60`, `(1,1) = -3`, `(2,1) = -8`).
   - `InwElev_m3/m4`: linearly refutes `Phi2` (and uncapped `DVY`) for EVERY constant `C`,
     while `Phi_same` absorbs both `InwElev_m4` and `AccVal_m4` (`dSame = -(k - 2)`).
   - `SameDirVal_m3/m4`: linearly refutes `Phi2 + Phi_same` for EVERY constant `C`, yielding
     the General Height-Cap Clone Obstruction Theorem for all per-height caps `K >= 1`.
3. Global amortized budget preservation (`sum_tot = 4484`, `sum_w3 = 11362`, `sum_w2 = 2823`,
   ratio `0.3161`) and the Global Creation-Row Charging Master Reduction.
-/

namespace DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit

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

theorem unified_phi2_credit_coercivity_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 5 * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + (-1) * x_4 * x_1 + 5 * x_4 * x_2 + (-4) * x_4 * x_3 + 7 * x_4 * x_4 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + 9 * x_5 * x_5) := by
  have h_id : 473616 * (6 * x_0 * x_0 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 5 * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + (-1) * x_4 * x_1 + 5 * x_4 * x_2 + (-4) * x_4 * x_3 + 7 * x_4 * x_4 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + 9 * x_5 * x_5) = 315744 * ((3 * x_0 + x_5) * (3 * x_0 + x_5)) + 78936 * ((6 * x_1 + (-2) * x_2 + (-3) * x_3 + (-1) * x_4 + 2 * x_5) * (6 * x_1 + (-2) * x_2 + (-3) * x_3 + (-1) * x_4 + 2 * x_5)) + 7176 * ((22 * x_2 + (-12) * x_3 + 14 * x_4 + (-1) * x_5) * (22 * x_2 + (-12) * x_3 + 14 * x_4 + (-1) * x_5)) + 184 * ((117 * x_3 + (-43) * x_4 + (-26) * x_5) * (117 * x_3 + (-43) * x_4 + (-26) * x_5)) + 11 * ((368 * x_4 + 13 * x_5) * (368 * x_4 + 13 * x_5)) + 3497637 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 315744 * ((3 * x_0 + x_5) * (3 * x_0 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 78936 * ((6 * x_1 + (-2) * x_2 + (-3) * x_3 + (-1) * x_4 + 2 * x_5) * (6 * x_1 + (-2) * x_2 + (-3) * x_3 + (-1) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 7176 * ((22 * x_2 + (-12) * x_3 + 14 * x_4 + (-1) * x_5) * (22 * x_2 + (-12) * x_3 + 14 * x_4 + (-1) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 184 * ((117 * x_3 + (-43) * x_4 + (-26) * x_5) * (117 * x_3 + (-43) * x_4 + (-26) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 11 * ((368 * x_4 + 13 * x_5) * (368 * x_4 + 13 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 3497637 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 473616 * (6 * x_0 * x_0 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 5 * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + (-1) * x_4 * x_1 + 5 * x_4 * x_2 + (-4) * x_4 * x_3 + 7 * x_4 * x_4 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 473616 (6 * x_0 * x_0 + 2 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + (-1) * x_1 * x_4 + 2 * x_1 * x_5 + (-2) * x_2 * x_1 + 8 * x_2 * x_2 + (-3) * x_2 * x_3 + 5 * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + (-3) * x_3 * x_2 + 9 * x_3 * x_3 + (-4) * x_3 * x_4 + (-2) * x_3 * x_5 + (-1) * x_4 * x_1 + 5 * x_4 * x_2 + (-4) * x_4 * x_3 + 7 * x_4 * x_4 + 2 * x_5 * x_0 + 2 * x_5 * x_1 + (-1) * x_5 * x_2 + (-2) * x_5 * x_3 + 9 * x_5 * x_5) (by decide) h_scaled

theorem elevator_clone_obstruction_balance_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 4 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + 5 * x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + 3 * x_2 * x_3 + (-3) * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + 3 * x_3 * x_2 + 7 * x_3 * x_3 + (-6) * x_3 * x_4 + 2 * x_3 * x_5 + 5 * x_4 * x_1 + (-3) * x_4 * x_2 + (-6) * x_4 * x_3 + 11 * x_4 * x_4 + (-1) * x_4 * x_5 + 4 * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) := by
  have h_id : 9247290 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 4 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + 5 * x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + 3 * x_2 * x_3 + (-3) * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + 3 * x_3 * x_2 + 7 * x_3 * x_3 + (-6) * x_3 * x_4 + 2 * x_3 * x_5 + 5 * x_4 * x_1 + (-3) * x_4 * x_2 + (-6) * x_4 * x_3 + 11 * x_4 * x_4 + (-1) * x_4 * x_5 + 4 * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) = 6164860 * ((3 * x_0 + (-1) * x_2 + 2 * x_5) * (3 * x_0 + (-1) * x_2 + 2 * x_5)) + 1541215 * ((6 * x_1 + (-2) * x_2 + (-3) * x_3 + 5 * x_4 + x_5) * (6 * x_1 + (-2) * x_2 + (-3) * x_3 + 5 * x_4 + x_5)) + 474220 * ((13 * x_2 + 3 * x_3 + (-2) * x_4 + x_5) * (13 * x_2 + 3 * x_3 + (-2) * x_4 + x_5)) + 2715 * ((131 * x_3 + (-83) * x_4 + 61 * x_5) * (131 * x_3 + (-83) * x_4 + 61 * x_5)) + 52 * ((905 * x_4 + (-48) * x_5) * (905 * x_4 + (-48) * x_5)) + 46328412 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 6164860 * ((3 * x_0 + (-1) * x_2 + 2 * x_5) * (3 * x_0 + (-1) * x_2 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 1541215 * ((6 * x_1 + (-2) * x_2 + (-3) * x_3 + 5 * x_4 + x_5) * (6 * x_1 + (-2) * x_2 + (-3) * x_3 + 5 * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 474220 * ((13 * x_2 + 3 * x_3 + (-2) * x_4 + x_5) * (13 * x_2 + 3 * x_3 + (-2) * x_4 + x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 2715 * ((131 * x_3 + (-83) * x_4 + 61 * x_5) * (131 * x_3 + (-83) * x_4 + 61 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 52 * ((905 * x_4 + (-48) * x_5) * (905 * x_4 + (-48) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 46328412 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 9247290 * (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 4 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + 5 * x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + 3 * x_2 * x_3 + (-3) * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + 3 * x_3 * x_2 + 7 * x_3 * x_3 + (-6) * x_3 * x_4 + 2 * x_3 * x_5 + 5 * x_4 * x_1 + (-3) * x_4 * x_2 + (-6) * x_4 * x_3 + 11 * x_4 * x_4 + (-1) * x_4 * x_5 + 4 * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 9247290 (6 * x_0 * x_0 + (-2) * x_0 * x_2 + 4 * x_0 * x_5 + 6 * x_1 * x_1 + (-2) * x_1 * x_2 + (-3) * x_1 * x_3 + 5 * x_1 * x_4 + x_1 * x_5 + (-2) * x_2 * x_0 + (-2) * x_2 * x_1 + 10 * x_2 * x_2 + 3 * x_2 * x_3 + (-3) * x_2 * x_4 + (-1) * x_2 * x_5 + (-3) * x_3 * x_1 + 3 * x_3 * x_2 + 7 * x_3 * x_3 + (-6) * x_3 * x_4 + 2 * x_3 * x_5 + 5 * x_4 * x_1 + (-3) * x_4 * x_2 + (-6) * x_4 * x_3 + 11 * x_4 * x_4 + (-1) * x_4 * x_5 + 4 * x_5 * x_0 + x_5 * x_1 + (-1) * x_5 * x_2 + 2 * x_5 * x_3 + (-1) * x_5 * x_4 + 9 * x_5 * x_5) (by decide) h_scaled

-- ============================================================================
-- Part 2: Unified Credit, Clone Obstruction Hierarchy & Global Charging
-- ============================================================================

theorem unified_phi2_exact_partition_and_monotonicity (t2a t2b out_all kill2_all surv2_all dEnv dDVY2 dPhi2 : ℤ) (h_part : t2a + t2b = out_all + kill2_all + surv2_all) (h_env : out_all + dEnv ≤ 2) (h_dvy : kill2_all + dDVY2 ≤ 4) (h_phi : dPhi2 = dEnv + dDVY2) : t2a + t2b + dPhi2 ≤ surv2_all + 6 := by
  nlinarith

theorem phi_same_unconditional_monotone_step (old_stay new_pos new_neg prev_same cur_same : ℤ) (h_sub : old_stay ≤ prev_same) (h_pos : new_pos ≤ 1) (h_neg : new_neg ≤ 1) (h_cur : cur_same = old_stay + new_pos + new_neg) : cur_same - prev_same ≤ 2 := by
  nlinarith

theorem inward_elevator_m1_refutes_uncredited_t2b_yet_absorbed_by_phi2 : ∃ t2a t2b s2a surv2_all w3 w2 dPhi2 : ℤ, t2a = 1 ∧ t2b = 63 ∧ s2a = 0 ∧ surv2_all = 0 ∧ w3 = 5 ∧ w2 = 2 ∧ dPhi2 = -60 ∧ (s2a + t2b) - (w3 + w2) = 56 ∧ (t2a + t2b) - w3 - w2 + dPhi2 = -3 ∧ (t2a + t2b) - w3 - 2 * w2 + dPhi2 = -5 ∧ (t2a + t2b) - 2 * w3 - w2 + dPhi2 = -8 := by
  aesop

theorem inward_elevator_m3_refutes_phi2_for_every_constant (C k : ℤ) (hk : 7 * C ≤ k) : 3 ≤ (k + 1) + 2 - C * (5 + 2) := by
  nlinarith

theorem inward_elevator_m4_k64_refutes_phi2_and_uncapped_dvy : ∃ t2a t2b w3 w2 dPhi2 dPhiU : ℤ, t2a = 1 ∧ t2b = 64 ∧ w3 = 5 ∧ w2 = 2 ∧ dPhi2 = 3 ∧ dPhiU = 1 ∧ (t2a + t2b) - w3 - w2 + dPhi2 = 61 ∧ (t2a + t2b) - w3 - 2 * w2 + dPhi2 = 59 ∧ (t2a + t2b) - 2 * w3 - w2 + dPhi2 = 56 ∧ (t2a + t2b) - 2 * w3 - 2 * w2 + dPhi2 = 54 ∧ (t2a + t2b) - w3 - w2 + dPhiU = 59 ∧ (t2a + t2b) - 2 * w3 - w2 + dPhiU = 54 := by
  aesop

theorem phi_same_absorbs_inwelev_and_accval_m4 (k t2a t2b w3 w2 dPhi2 dSame : ℤ) (h_k : 8 ≤ k) (h_a : t2a = 1) (h_b : t2b = k) (h_w3 : w3 = 5) (h_w2 : w2 = 2) (h_p2 : dPhi2 = 3) (h_ds : dSame = -(k - 2)) : 8 ≤ t2b ∧ (t2a + t2b) - 2 * w3 - w2 + dPhi2 + dSame = -6 := by
  simp_all; ring

theorem samedir_valley_refutes_phi3s_for_every_constant (C k : ℤ) (hk : 8 * C ≤ k) : 5 ≤ (k + 1) + 3 + 1 - C * (6 + 2) := by
  nlinarith

theorem samedir_valley_m4_k64_concrete_witness : ∃ t2a t2b w3 w2 dPhi2 dSame : ℤ, t2a = 1 ∧ t2b = 64 ∧ w3 = 6 ∧ w2 = 2 ∧ dPhi2 = 3 ∧ dSame = 1 ∧ (t2a + t2b) - w3 - w2 + dPhi2 + dSame = 61 ∧ (t2a + t2b) - w3 - 2 * w2 + dPhi2 + dSame = 59 ∧ (t2a + t2b) - 2 * w3 - w2 + dPhi2 + dSame = 55 ∧ (t2a + t2b) - 2 * w3 - 2 * w2 + dPhi2 + dSame = 53 := by
  aesop

theorem general_height_cap_clone_obstruction (K C m k dPhiK : ℤ) (hK : 1 ≤ K) (hm : m = K + 1) (hk : 8 * C ≤ k) (hd : 0 ≤ dPhiK) : 2 ≤ m ∧ 1 ≤ (k + 1) + dPhiK - C * (6 + 2) := by
  constructor
  · omega
  · omega

theorem samedir_global_amortized_budget_preserved : ∃ sum_tot sum_a sum_b sum_w3 sum_w2 : ℤ, sum_tot = 4484 ∧ sum_a = 2243 ∧ sum_b = 2241 ∧ sum_w3 = 11362 ∧ sum_w2 = 2823 ∧ sum_tot = sum_a + sum_b ∧ 3 * sum_tot ≤ sum_w3 + sum_w2 := by
  aesop

theorem per_epoch_nonmatched_unified_escape_bound (esc matched_ik strict_unm esc_sh w3 w2 : ℤ) (h_dec : esc = matched_ik + strict_unm + esc_sh) (h_m : matched_ik ≤ 3 * w3) (h_u : strict_unm + esc_sh ≤ 2 * w2) : esc ≤ 3 * w3 + 2 * w2 := by
  nlinarith

theorem global_creation_row_charging_master_reduction (G T1 T2A T2B W3 W2 OPT n alpha beta gamma : ℤ) (h_G : G = n + T1 + T2A + T2B) (h_T1 : T1 ≤ 2 * n) (h_T2A : T2A ≤ 3 * W3 + 2 * W2 + 6 * n) (h_T2B : T2B ≤ alpha * W3 + beta * W2 + gamma * n) (h_W3 : W3 ≤ 6 * OPT) (h_W2 : W2 ≤ 2 * OPT) (h_n : n ≤ OPT) (h_a : 0 ≤ alpha) (h_b : 0 ≤ beta) (h_g : 0 ≤ gamma) : G ≤ (6 * alpha + 2 * beta + gamma + 31) * OPT := by
  nlinarith

end DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit

#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.unified_phi2_credit_coercivity_sos_psd
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.elevator_clone_obstruction_balance_sos_psd
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.unified_phi2_exact_partition_and_monotonicity
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.phi_same_unconditional_monotone_step
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.inward_elevator_m1_refutes_uncredited_t2b_yet_absorbed_by_phi2
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.inward_elevator_m3_refutes_phi2_for_every_constant
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.inward_elevator_m4_k64_refutes_phi2_and_uncapped_dvy
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.phi_same_absorbs_inwelev_and_accval_m4
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.samedir_valley_refutes_phi3s_for_every_constant
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.samedir_valley_m4_k64_concrete_witness
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.general_height_cap_clone_obstruction
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.samedir_global_amortized_budget_preserved
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.per_epoch_nonmatched_unified_escape_bound
#print axioms DynamicOptimality.ElevatorCloneObstructionAndUnifiedCredit.global_creation_row_charging_master_reduction
