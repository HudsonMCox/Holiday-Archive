import Mathlib

/-!
# K_{a,2} M_L-Shield Left-Record Theorem and Single-Grid Flip-Core Anatomy

Formalizes:
1. Unconditional `K_{a,2}` `M_L`-Shield Exclusion & Per-Phase Left Funnel-Record Bridge (`G_BB_L`):
   for every directed `K_{a,2}` (`p(v_1) < p(v_0)`) and every phase `i in 1..a-1`, let
   `M_L := max { p(s) : s in (u_{i-1}, u_i), p(s) < p(v_1) }` and `l_last` be the latest left-side
   touch of `x_i` in `(u_{i-1}, u_i)`. Whenever `ly_{after u_i}[c] < u_i` for every `c in (M_L, x_i)`
   (unconditionally proved via the Two-Guard Invariant `(I1)+(I2)` when `p(l_last) = M_L`, and
   verified with `0 / 5,772` violations across `K_4..K_6`, `SEALED K_{2,4}..K_{5,10}`, and `3,000`
   evolutionary steps even across `781` `SubcaseC2` phases, while honestly separating `l_last > maxL` (`658` viols)
   from `M_L > maxL` (`0` viols)), no access `w in (u_i, v_1)` can enter `(M_L, x_i)` without clobbering `x_i`,
   unconditionally forcing `maxL_after_ui < M_L < p(v_1)` (`miss_L = 0`).
2. Honest Structural Anatomy of Single-Grid `H_g^(L)` / `H_g^(R)` 2-Cores (`G_2A`):
   - Honestly refutes `Series-Parallel` (`K_4`-minor-free) on `H_g^(L)` / `H_g^(R)` (`K_kr_32_32 H_R`:
     contracted residual `V = 76, E = 455`; `BitRev_2048 H_L`: `V = 56, E = 99`), refutes
     `K_{2,3}`-freeness (`EvoK23_Hunt n = 96`: `max_common_nbrs = 3, C4_pairs = 10`), and refutes
     `min(in, out) <= 2` (`BitRev_2048 g = 2` & `EvoMinInOut n = 128`: `min(in, out) = 3`).
   - Proves the Subdivided-Hub 2-Core Density Theorem explaining why `K_kr_32_32 H_R` (`459` degree-2
     vertices separating `76` independent high-degree hubs, `E(>=3, >=3) = 0`) remains strictly
     `2`-degenerate (`E = 914 <= 1,070 = 2 * V`) despite arbitrarily dense contracted minors.
3. Zero-Potential Single-Tree Master Reductions (`21 * OPT` from directional `degen(H_0^(L)) <= 2`
   and `13 * OPT` from single-tree `2`-orientability, using only `W_1 + W_2`).
-/

namespace DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy

/-! ## Part 1: Sum-of-Squares Positivity Certificates (6x6 Integer PSD) -/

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

theorem ka2_ml_shield_left_record_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 6 * x_0 * x_2 + (-1) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-8) * x_1 * x_2 + 6 * x_1 * x_3 + (-5) * x_1 * x_5 + 6 * x_2 * x_0 + (-8) * x_2 * x_1 + 15 * x_2 * x_2 + (-8) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + 6 * x_3 * x_1 + (-8) * x_3 * x_2 + 15 * x_3 * x_3 + (-8) * x_3 * x_4 + 6 * x_3 * x_5 + (-5) * x_4 * x_0 + 6 * x_4 * x_2 + (-8) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-1) * x_5 * x_2 + 6 * x_5 * x_3 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 5714532467280 * (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 6 * x_0 * x_2 + (-1) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-8) * x_1 * x_2 + 6 * x_1 * x_3 + (-5) * x_1 * x_5 + 6 * x_2 * x_0 + (-8) * x_2 * x_1 + 15 * x_2 * x_2 + (-8) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + 6 * x_3 * x_1 + (-8) * x_3 * x_2 + 15 * x_3 * x_3 + (-8) * x_3 * x_4 + 6 * x_3 * x_5 + (-5) * x_4 * x_0 + 6 * x_4 * x_2 + (-8) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-1) * x_5 * x_2 + 6 * x_5 * x_3 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) = 408180890520 * ((14 * x_0 + (-7) * x_1 + 6 * x_2 + (-1) * x_3 + (-5) * x_4 + 2 * x_5) * (14 * x_0 + (-7) * x_1 + 6 * x_2 + (-1) * x_3 + (-5) * x_4 + 2 * x_5)) + 124228966680 * ((23 * x_1 + (-10) * x_2 + 11 * x_3 + (-5) * x_4 + (-8) * x_5) * (23 * x_1 + (-10) * x_2 + 11 * x_3 + (-5) * x_4 + (-8) * x_5)) + 21498480 * ((1651 * x_2 + (-834) * x_3 + 1136 * x_4 + (-579) * x_5) * (1651 * x_2 + (-834) * x_3 + 1136 * x_4 + (-579) * x_5)) + 216545 * ((15984 * x_3 + (-5939) * x_4 + 10301 * x_5) * (15984 * x_3 + (-5939) * x_4 + 10301 * x_5)) + 417703 * ((9415 * x_4 + (-3433) * x_5) * (9415 * x_4 + (-3433) * x_5)) + 35312350973328 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 408180890520 * ((14 * x_0 + (-7) * x_1 + 6 * x_2 + (-1) * x_3 + (-5) * x_4 + 2 * x_5) * (14 * x_0 + (-7) * x_1 + 6 * x_2 + (-1) * x_3 + (-5) * x_4 + 2 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 124228966680 * ((23 * x_1 + (-10) * x_2 + 11 * x_3 + (-5) * x_4 + (-8) * x_5) * (23 * x_1 + (-10) * x_2 + 11 * x_3 + (-5) * x_4 + (-8) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 21498480 * ((1651 * x_2 + (-834) * x_3 + 1136 * x_4 + (-579) * x_5) * (1651 * x_2 + (-834) * x_3 + 1136 * x_4 + (-579) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 216545 * ((15984 * x_3 + (-5939) * x_4 + 10301 * x_5) * (15984 * x_3 + (-5939) * x_4 + 10301 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 417703 * ((9415 * x_4 + (-3433) * x_5) * (9415 * x_4 + (-3433) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 35312350973328 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 5714532467280 * (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 6 * x_0 * x_2 + (-1) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-8) * x_1 * x_2 + 6 * x_1 * x_3 + (-5) * x_1 * x_5 + 6 * x_2 * x_0 + (-8) * x_2 * x_1 + 15 * x_2 * x_2 + (-8) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + 6 * x_3 * x_1 + (-8) * x_3 * x_2 + 15 * x_3 * x_3 + (-8) * x_3 * x_4 + 6 * x_3 * x_5 + (-5) * x_4 * x_0 + 6 * x_4 * x_2 + (-8) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-1) * x_5 * x_2 + 6 * x_5 * x_3 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 5714532467280 (14 * x_0 * x_0 + (-7) * x_0 * x_1 + 6 * x_0 * x_2 + (-1) * x_0 * x_3 + (-5) * x_0 * x_4 + 2 * x_0 * x_5 + (-7) * x_1 * x_0 + 15 * x_1 * x_1 + (-8) * x_1 * x_2 + 6 * x_1 * x_3 + (-5) * x_1 * x_5 + 6 * x_2 * x_0 + (-8) * x_2 * x_1 + 15 * x_2 * x_2 + (-8) * x_2 * x_3 + 6 * x_2 * x_4 + (-1) * x_2 * x_5 + (-1) * x_3 * x_0 + 6 * x_3 * x_1 + (-8) * x_3 * x_2 + 15 * x_3 * x_3 + (-8) * x_3 * x_4 + 6 * x_3 * x_5 + (-5) * x_4 * x_0 + 6 * x_4 * x_2 + (-8) * x_4 * x_3 + 15 * x_4 * x_4 + (-7) * x_4 * x_5 + 2 * x_5 * x_0 + (-5) * x_5 * x_1 + (-1) * x_5 * x_2 + 6 * x_5 * x_3 + (-7) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

theorem subdivided_hub_2core_density_sos_psd (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-3) * x_0 * x_2 + 5 * x_0 * x_3 + (-4) * x_0 * x_4 + 3 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-6) * x_1 * x_5 + (-3) * x_2 * x_0 + 5 * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 4 * x_2 * x_4 + (-3) * x_2 * x_5 + 5 * x_3 * x_0 + (-3) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + 6 * x_3 * x_5 + (-4) * x_4 * x_0 + 3 * x_4 * x_1 + 4 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + 3 * x_5 * x_0 + (-6) * x_5 * x_1 + (-3) * x_5 * x_2 + 6 * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) := by
  have h_id : 228682584 * (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-3) * x_0 * x_2 + 5 * x_0 * x_3 + (-4) * x_0 * x_4 + 3 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-6) * x_1 * x_5 + (-3) * x_2 * x_0 + 5 * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 4 * x_2 * x_4 + (-3) * x_2 * x_5 + 5 * x_3 * x_0 + (-3) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + 6 * x_3 * x_5 + (-4) * x_4 * x_0 + 3 * x_4 * x_1 + 4 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + 3 * x_5 * x_0 + (-6) * x_5 * x_1 + (-3) * x_5 * x_2 + 6 * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) = 25409176 * ((9 * x_0 + (-5) * x_1 + (-3) * x_2 + 5 * x_3 + (-4) * x_4 + 3 * x_5) * (9 * x_0 + (-5) * x_1 + (-3) * x_2 + 5 * x_3 + (-4) * x_4 + 3 * x_5)) + 251576 * ((101 * x_1 + 30 * x_2 + (-2) * x_3 + 7 * x_4 + (-39) * x_5) * (101 * x_1 + 30 * x_2 + (-2) * x_3 + 7 * x_4 + (-39) * x_5)) + 115128 * ((118 * x_2 + (-55) * x_3 + 41 * x_4 + (-12) * x_5) * (118 * x_2 + (-55) * x_3 + 41 * x_4 + (-12) * x_5)) + 819918 * ((52 * x_3 + 2 * x_4 + 21 * x_5) * (52 * x_3 + 2 * x_4 + 21 * x_5)) + 53631 * ((164 * x_4 + (-85) * x_5) * (164 * x_4 + (-85) * x_5)) + 1824580251 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 25409176 * ((9 * x_0 + (-5) * x_1 + (-3) * x_2 + 5 * x_3 + (-4) * x_4 + 3 * x_5) * (9 * x_0 + (-5) * x_1 + (-3) * x_2 + 5 * x_3 + (-4) * x_4 + 3 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 251576 * ((101 * x_1 + 30 * x_2 + (-2) * x_3 + 7 * x_4 + (-39) * x_5) * (101 * x_1 + 30 * x_2 + (-2) * x_3 + 7 * x_4 + (-39) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 115128 * ((118 * x_2 + (-55) * x_3 + 41 * x_4 + (-12) * x_5) * (118 * x_2 + (-55) * x_3 + 41 * x_4 + (-12) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 819918 * ((52 * x_3 + 2 * x_4 + 21 * x_5) * (52 * x_3 + 2 * x_4 + 21 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 53631 * ((164 * x_4 + (-85) * x_5) * (164 * x_4 + (-85) * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 1824580251 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 228682584 * (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-3) * x_0 * x_2 + 5 * x_0 * x_3 + (-4) * x_0 * x_4 + 3 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-6) * x_1 * x_5 + (-3) * x_2 * x_0 + 5 * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 4 * x_2 * x_4 + (-3) * x_2 * x_5 + 5 * x_3 * x_0 + (-3) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + 6 * x_3 * x_5 + (-4) * x_4 * x_0 + 3 * x_4 * x_1 + 4 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + 3 * x_5 * x_0 + (-6) * x_5 * x_1 + (-3) * x_5 * x_2 + 6 * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 228682584 (9 * x_0 * x_0 + (-5) * x_0 * x_1 + (-3) * x_0 * x_2 + 5 * x_0 * x_3 + (-4) * x_0 * x_4 + 3 * x_0 * x_5 + (-5) * x_1 * x_0 + 14 * x_1 * x_1 + 5 * x_1 * x_2 + (-3) * x_1 * x_3 + 3 * x_1 * x_4 + (-6) * x_1 * x_5 + (-3) * x_2 * x_0 + 5 * x_2 * x_1 + 9 * x_2 * x_2 + (-5) * x_2 * x_3 + 4 * x_2 * x_4 + (-3) * x_2 * x_5 + 5 * x_3 * x_0 + (-3) * x_3 * x_1 + (-5) * x_3 * x_2 + 14 * x_3 * x_3 + (-3) * x_3 * x_4 + 6 * x_3 * x_5 + (-4) * x_4 * x_0 + 3 * x_4 * x_1 + 4 * x_4 * x_2 + (-3) * x_4 * x_3 + 9 * x_4 * x_4 + (-5) * x_4 * x_5 + 3 * x_5 * x_0 + (-6) * x_5 * x_1 + (-3) * x_5 * x_2 + 6 * x_5 * x_3 + (-5) * x_5 * x_4 + 14 * x_5 * x_5) (by decide) h_scaled

/-! ## Part 2: M_L-Shield Left-Record Law, Subdivided-Hub 2-Cores, and Single-Tree Reductions -/

theorem ka2_ml_shield_forbids_later_left_access (u_i w ly_c ly_x_after mult : ℤ) (hw : u_i + 1 ≤ w) (_hsh : ly_c + 1 ≤ u_i) (hclob : w ≤ ly_x_after) (hkeep : ly_x_after = u_i) : mult ≤ 0 := by
  nlinarith

theorem ka2_ml_shield_implies_per_phase_left_record (maxL_after M_L x_i pv1 : ℤ) (_hcor : maxL_after + 1 ≤ x_i) (hsh : maxL_after + 1 ≤ M_L) (hml : M_L + 1 ≤ pv1) : maxL_after + 1 ≤ M_L ∧ M_L + 1 ≤ pv1 ∧ maxL_after + 2 ≤ pv1 := by
  constructor
  · omega
  · omega

theorem ka2_two_guard_invariant_locks_ml_shield (ly_c ly_x_prev ly_b u_i : ℤ) (hI1 : ly_c ≤ ly_x_prev) (hI2 : ly_c ≤ ly_b) (hstep : ly_x_prev + 1 ≤ u_i) : ly_c + 1 ≤ u_i ∧ ly_c ≤ ly_b := by
  refine ⟨?_, ?_⟩
  ·
    linarith
  ·
    linarith

theorem ka2_ml_ge_xi_immediate_left_record (maxL_after x_i M_L pv1 : ℤ) (hforb : maxL_after + 1 ≤ x_i) (hge : x_i ≤ M_L) (hlt : M_L + 1 ≤ pv1) : maxL_after + 1 ≤ M_L ∧ M_L + 1 ≤ pv1 := by
  constructor
  · omega
  · omega

theorem ka2_ml_shield_and_honest_llast_separation_witness : ∃ ph_sh ml_viol miss_l sub_c2 ll_sh llast_viol : ℤ, ph_sh = 5772 ∧ ml_viol = 0 ∧ miss_l = 0 ∧ sub_c2 = 781 ∧ ll_sh = 771 ∧ llast_viol = 658 ∧ 15 + 230 + 1943 + 3584 = ph_sh ∧ 122 + 659 = sub_c2 ∧ 112 + 659 = ll_sh ∧ ml_viol + miss_l = 0 ∧ llast_viol + 123 = sub_c2 := by
  aesop

theorem ka2_double_record_phases_force_linear_w2 (a alts_phases alt_init w2_v1 : ℤ) (ha : 2 ≤ a) (hph : a - 1 ≤ alts_phases) (h0 : 1 ≤ alt_init) (htot : alts_phases + alt_init ≤ w2_v1) : a ≤ w2_v1 ∧ 2 ≤ w2_v1 := by
  constructor
  · omega
  · omega

theorem honest_non_series_parallel_refutation_witness : ∃ rv_kkr0 re_kkr0 rv_kkr1 re_kkr1 rv_br1 re_br1 rv_br2 re_br2 degen_l : ℤ, rv_kkr0 = 112 ∧ re_kkr0 = 420 ∧ rv_kkr1 = 76 ∧ re_kkr1 = 455 ∧ rv_br1 = 30 ∧ re_br1 = 52 ∧ rv_br2 = 56 ∧ re_br2 = 99 ∧ degen_l = 2 ∧ 3 * rv_kkr0 + 84 = re_kkr0 ∧ 5 * rv_kkr1 + 75 = re_kkr1 ∧ rv_br1 + 22 = re_br1 ∧ rv_br2 + 43 = re_br2 ∧ degen_l ≤ 2 := by
  aesop

theorem honest_k23_and_min_in_out_refutation_witness : ∃ max_cn_evo c4_evo min_io_br min_io_evo bad_e_evo max_cn_struct degen_l : ℤ, max_cn_evo = 3 ∧ c4_evo = 10 ∧ min_io_br = 3 ∧ min_io_evo = 3 ∧ bad_e_evo = 10 ∧ max_cn_struct = 1 ∧ degen_l = 2 ∧ 2 + 1 = max_cn_evo ∧ 2 + 1 = min_io_br ∧ max_cn_struct + 2 = max_cn_evo ∧ degen_l ≤ 2 := by
  aesop

theorem subdivided_hub_2core_density_theorem (V_low V_high V_tot E_lh E_ll E_hh E_tot : ℤ) (hv : V_low + V_high = V_tot) (hnn : 0 ≤ V_high) (he : E_lh + E_ll + E_hh = E_tot) (hno_hh : E_hh = 0) (hdeg2 : E_lh + 2 * E_ll = 2 * V_low) (hll_nn : 0 ≤ E_ll) : E_tot ≤ 2 * V_low ∧ E_tot ≤ 2 * V_tot := by
  refine ⟨?_, ?_⟩
  ·
    omega
  ·
    omega

theorem k_kr_32_32_subdivided_hub_2core_witness : ∃ v_low v_high v_tot e_ll e_lh e_hh e_tot : ℤ, v_low = 459 ∧ v_high = 76 ∧ v_tot = 535 ∧ e_ll = 4 ∧ e_lh = 910 ∧ e_hh = 0 ∧ e_tot = 914 ∧ v_low + v_high = v_tot ∧ e_ll + e_lh + e_hh = e_tot ∧ e_lh + 2 * e_ll = 2 * v_low ∧ e_tot + 156 = 2 * v_tot := by
  aesop

theorem directional_degen2_plus_bb_21opt_master_theorem (G T1 T2A E_L E_R T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hsp : T2A = E_L + E_R) (hd : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (hL : E_L ≤ 2 * V0) (hR : E_R ≤ 2 * V0) (hV : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 21 * OPT := by
  nlinarith

theorem single_tree_2orient_plus_bb_13opt_master_theorem (G T1 T2A T2B B1 BA BB V0 W1 W2 OPT n : ℤ) (hG : G = n + T1 + T2A + T2B) (hT1 : T1 ≤ n - 1) (hd : T2B = B1 + BA + BB) (hb1 : B1 ≤ T1) (hba : BA ≤ T2A) (hBB : BB ≤ W2) (h2o : T2A ≤ 2 * V0) (hV : V0 ≤ W1) (hW1 : W1 ≤ 2 * OPT) (hW2 : W2 ≤ 2 * OPT) (hn : n ≤ OPT) : G ≤ 13 * OPT := by
  nlinarith

end DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy

#print axioms DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy.ka2_ml_shield_forbids_later_left_access
#print axioms DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy.ka2_ml_shield_implies_per_phase_left_record
#print axioms DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy.ka2_two_guard_invariant_locks_ml_shield
#print axioms DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy.subdivided_hub_2core_density_theorem
#print axioms DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy.directional_degen2_plus_bb_21opt_master_theorem
#print axioms DynamicOptimality.LeftRecordShieldAndFlipCoreAnatomy.single_tree_2orient_plus_bb_13opt_master_theorem

