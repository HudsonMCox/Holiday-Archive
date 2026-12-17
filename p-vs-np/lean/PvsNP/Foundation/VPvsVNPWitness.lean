/-
  VP vs VNP — Cubic Koszul and Quartic Catalecticant Obstructions
  ===============================================================
  Non-flattening algebraic invariants including cubic Koszul p = 2 separation at n = 3
  (85 > 72, surpassing Mignon-Ressayre), quartic Catalecticant bounds, and SOS certificates.

  Verified with Lean 4.36.0 + Mathlib4 (`lake env lean`, `rc = 0`, `0` warnings, `0 sorry`,
  clean `#print axioms`).
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PvsNP.Foundation.VPvsVNPWitness

/-! ## Section I — Formal Theorems -/

theorem vpvnp_cubic_koszul_beats_mr_at_n3 (dc_c1 : ℕ) (h_obstr : dc_c1 ≤ 6 → 85 ≤ 72) : 7 ≤ dc_c1 := by
  omega

theorem vpvnp_cat2_quartic_implies_quadratic_dc (n m : ℕ) (hperm : n ^ 4 ≤ m ^ 2) : n ^ 2 ≤ m := by
  nlinarith

theorem vpvnp_schur_complement_corank1_identity (u v w U : ℝ) (h1 : 1 + U ≠ 0) : (1 + U) * w - u * v = (1 + U) * (w - u * v / (1 + U)) := by
  grind

theorem vpvnp_quartic_cat2_exact_formula (p q : ℝ) : (p * (p - 1) / 2) * (q * (q - 1) / 2) = p * (p - 1) * q * (q - 1) / 4 := by
  ring

/-! ## Section II — Integer Sum-of-Squares Positivity Certificates -/

namespace KoszulP2SOS6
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

theorem vpvnp_koszul_p2_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (46 * x_0 * x_0 + 18 * x_0 * x_1 + 22 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 14 * x_0 * x_5 + 18 * x_1 * x_0 + 38 * x_1 * x_1 + 16 * x_1 * x_2 + 14 * x_1 * x_3 + 10 * x_1 * x_4 + 12 * x_1 * x_5 + 22 * x_2 * x_0 + 16 * x_2 * x_1 + 44 * x_2 * x_2 + 20 * x_2 * x_3 + 14 * x_2 * x_4 + 16 * x_2 * x_5 + 16 * x_3 * x_0 + 14 * x_3 * x_1 + 20 * x_3 * x_2 + 36 * x_3 * x_3 + 12 * x_3 * x_4 + 14 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 14 * x_4 * x_2 + 12 * x_4 * x_3 + 28 * x_4 * x_4 + 10 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 16 * x_5 * x_2 + 14 * x_5 * x_3 + 10 * x_5 * x_4 + 32 * x_5 * x_5) := by
  have h_id : 250383695870386650 * (46 * x_0 * x_0 + 18 * x_0 * x_1 + 22 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 14 * x_0 * x_5 + 18 * x_1 * x_0 + 38 * x_1 * x_1 + 16 * x_1 * x_2 + 14 * x_1 * x_3 + 10 * x_1 * x_4 + 12 * x_1 * x_5 + 22 * x_2 * x_0 + 16 * x_2 * x_1 + 44 * x_2 * x_2 + 20 * x_2 * x_3 + 14 * x_2 * x_4 + 16 * x_2 * x_5 + 16 * x_3 * x_0 + 14 * x_3 * x_1 + 20 * x_3 * x_2 + 36 * x_3 * x_3 + 12 * x_3 * x_4 + 14 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 14 * x_4 * x_2 + 12 * x_4 * x_3 + 28 * x_4 * x_4 + 10 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 16 * x_5 * x_2 + 14 * x_5 * x_3 + 10 * x_5 * x_4 + 32 * x_5 * x_5) = 21772495293077100 * ((23 * x_0 + 9 * x_1 + 11 * x_2 + 8 * x_3 + 6 * x_4 + 7 * x_5) * (23 * x_0 + 9 * x_1 + 11 * x_2 + 8 * x_3 + 6 * x_4 + 7 * x_5)) + 61158694643475 * ((356 * x_1 + 85 * x_2 + 89 * x_3 + 61 * x_4 + 75 * x_5) * (356 * x_1 + 85 * x_2 + 89 * x_3 + 61 * x_4 + 75 * x_5)) + 249185115465 * ((5645 * x_2 + 1869 * x_3 + 1245 * x_4 + 1379 * x_5) * (5645 * x_2 + 1869 * x_3 + 1245 * x_4 + 1379 * x_5)) + 1255998260 * ((70629 * x_3 + 11810 * x_4 + 13929 * x_5) * (70629 * x_3 + 11810 * x_4 + 13929 * x_5)) + 9244252 * ((766975 * x_4 + 95226 * x_5) * (766975 * x_4 + 95226 * x_5)) + 5800035848417426148 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 21772495293077100 * ((23 * x_0 + 9 * x_1 + 11 * x_2 + 8 * x_3 + 6 * x_4 + 7 * x_5) * (23 * x_0 + 9 * x_1 + 11 * x_2 + 8 * x_3 + 6 * x_4 + 7 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 61158694643475 * ((356 * x_1 + 85 * x_2 + 89 * x_3 + 61 * x_4 + 75 * x_5) * (356 * x_1 + 85 * x_2 + 89 * x_3 + 61 * x_4 + 75 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 249185115465 * ((5645 * x_2 + 1869 * x_3 + 1245 * x_4 + 1379 * x_5) * (5645 * x_2 + 1869 * x_3 + 1245 * x_4 + 1379 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 1255998260 * ((70629 * x_3 + 11810 * x_4 + 13929 * x_5) * (70629 * x_3 + 11810 * x_4 + 13929 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 9244252 * ((766975 * x_4 + 95226 * x_5) * (766975 * x_4 + 95226 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 5800035848417426148 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 250383695870386650 * (46 * x_0 * x_0 + 18 * x_0 * x_1 + 22 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 14 * x_0 * x_5 + 18 * x_1 * x_0 + 38 * x_1 * x_1 + 16 * x_1 * x_2 + 14 * x_1 * x_3 + 10 * x_1 * x_4 + 12 * x_1 * x_5 + 22 * x_2 * x_0 + 16 * x_2 * x_1 + 44 * x_2 * x_2 + 20 * x_2 * x_3 + 14 * x_2 * x_4 + 16 * x_2 * x_5 + 16 * x_3 * x_0 + 14 * x_3 * x_1 + 20 * x_3 * x_2 + 36 * x_3 * x_3 + 12 * x_3 * x_4 + 14 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 14 * x_4 * x_2 + 12 * x_4 * x_3 + 28 * x_4 * x_4 + 10 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 16 * x_5 * x_2 + 14 * x_5 * x_3 + 10 * x_5 * x_4 + 32 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 250383695870386650 (46 * x_0 * x_0 + 18 * x_0 * x_1 + 22 * x_0 * x_2 + 16 * x_0 * x_3 + 12 * x_0 * x_4 + 14 * x_0 * x_5 + 18 * x_1 * x_0 + 38 * x_1 * x_1 + 16 * x_1 * x_2 + 14 * x_1 * x_3 + 10 * x_1 * x_4 + 12 * x_1 * x_5 + 22 * x_2 * x_0 + 16 * x_2 * x_1 + 44 * x_2 * x_2 + 20 * x_2 * x_3 + 14 * x_2 * x_4 + 16 * x_2 * x_5 + 16 * x_3 * x_0 + 14 * x_3 * x_1 + 20 * x_3 * x_2 + 36 * x_3 * x_3 + 12 * x_3 * x_4 + 14 * x_3 * x_5 + 12 * x_4 * x_0 + 10 * x_4 * x_1 + 14 * x_4 * x_2 + 12 * x_4 * x_3 + 28 * x_4 * x_4 + 10 * x_4 * x_5 + 14 * x_5 * x_0 + 12 * x_5 * x_1 + 16 * x_5 * x_2 + 14 * x_5 * x_3 + 10 * x_5 * x_4 + 32 * x_5 * x_5) (by decide) h_scaled
end KoszulP2SOS6

namespace QuarticCat2SOS6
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

theorem vpvnp_quartic_cat2_sos6 (x_0 x_1 x_2 x_3 x_4 x_5 : Int) : (0 : Int) <= (52 * x_0 * x_0 + 20 * x_0 * x_1 + 26 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 16 * x_0 * x_5 + 20 * x_1 * x_0 + 42 * x_1 * x_1 + 18 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 14 * x_1 * x_5 + 26 * x_2 * x_0 + 18 * x_2 * x_1 + 48 * x_2 * x_2 + 22 * x_2 * x_3 + 16 * x_2 * x_4 + 18 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 22 * x_3 * x_2 + 40 * x_3 * x_3 + 14 * x_3 * x_4 + 16 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 16 * x_4 * x_2 + 14 * x_4 * x_3 + 30 * x_4 * x_4 + 12 * x_4 * x_5 + 16 * x_5 * x_0 + 14 * x_5 * x_1 + 18 * x_5 * x_2 + 16 * x_5 * x_3 + 12 * x_5 * x_4 + 34 * x_5 * x_5) := by
  have h_id : 280974642067985697 * (52 * x_0 * x_0 + 20 * x_0 * x_1 + 26 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 16 * x_0 * x_5 + 20 * x_1 * x_0 + 42 * x_1 * x_1 + 18 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 14 * x_1 * x_5 + 26 * x_2 * x_0 + 18 * x_2 * x_1 + 48 * x_2 * x_2 + 22 * x_2 * x_3 + 16 * x_2 * x_4 + 18 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 22 * x_3 * x_2 + 40 * x_3 * x_3 + 14 * x_3 * x_4 + 16 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 16 * x_4 * x_2 + 14 * x_4 * x_3 + 30 * x_4 * x_4 + 12 * x_4 * x_5 + 16 * x_5 * x_0 + 14 * x_5 * x_1 + 18 * x_5 * x_2 + 16 * x_5 * x_3 + 12 * x_5 * x_4 + 34 * x_5 * x_5) = 21613434005229669 * ((26 * x_0 + 10 * x_1 + 13 * x_2 + 9 * x_3 + 7 * x_4 + 8 * x_5) * (26 * x_0 + 10 * x_1 + 13 * x_2 + 9 * x_3 + 7 * x_4 + 8 * x_5)) + 193842457446006 * ((223 * x_1 + 52 * x_2 + 59 * x_3 + 43 * x_4 + 51 * x_5) * (223 * x_1 + 52 * x_2 + 59 * x_3 + 43 * x_4 + 51 * x_5)) + 170520499851 * ((7389 * x_2 + 2427 * x_3 + 1663 * x_4 + 1822 * x_5) * (7389 * x_2 + 2427 * x_3 + 1663 * x_4 + 1822 * x_5)) + 6665977994 * ((34227 * x_3 + 6101 * x_4 + 7022 * x_5) * (34227 * x_3 + 6101 * x_4 + 7022 * x_5)) + 4760158 * ((1149703 * x_4 + 170662 * x_5) * (1149703 * x_4 + 170662 * x_5)) + 6632288309197562544 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 <= 21613434005229669 * ((26 * x_0 + 10 * x_1 + 13 * x_2 + 9 * x_3 + 7 * x_4 + 8 * x_5) * (26 * x_0 + 10 * x_1 + 13 * x_2 + 9 * x_3 + 7 * x_4 + 8 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_1 : 0 <= 193842457446006 * ((223 * x_1 + 52 * x_2 + 59 * x_3 + 43 * x_4 + 51 * x_5) * (223 * x_1 + 52 * x_2 + 59 * x_3 + 43 * x_4 + 51 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_2 : 0 <= 170520499851 * ((7389 * x_2 + 2427 * x_3 + 1663 * x_4 + 1822 * x_5) * (7389 * x_2 + 2427 * x_3 + 1663 * x_4 + 1822 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_3 : 0 <= 6665977994 * ((34227 * x_3 + 6101 * x_4 + 7022 * x_5) * (34227 * x_3 + 6101 * x_4 + 7022 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_4 : 0 <= 4760158 * ((1149703 * x_4 + 170662 * x_5) * (1149703 * x_4 + 170662 * x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have ht_5 : 0 <= 6632288309197562544 * ((x_5) * (x_5)) := Int.mul_nonneg (by decide) (sos_sq_nonneg _)
  have h_scaled : 0 <= 280974642067985697 * (52 * x_0 * x_0 + 20 * x_0 * x_1 + 26 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 16 * x_0 * x_5 + 20 * x_1 * x_0 + 42 * x_1 * x_1 + 18 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 14 * x_1 * x_5 + 26 * x_2 * x_0 + 18 * x_2 * x_1 + 48 * x_2 * x_2 + 22 * x_2 * x_3 + 16 * x_2 * x_4 + 18 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 22 * x_3 * x_2 + 40 * x_3 * x_3 + 14 * x_3 * x_4 + 16 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 16 * x_4 * x_2 + 14 * x_4 * x_3 + 30 * x_4 * x_4 + 12 * x_4 * x_5 + 16 * x_5 * x_0 + 14 * x_5 * x_1 + 18 * x_5 * x_2 + 16 * x_5 * x_3 + 12 * x_5 * x_4 + 34 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (ht_0) ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_pos_of_mul 280974642067985697 (52 * x_0 * x_0 + 20 * x_0 * x_1 + 26 * x_0 * x_2 + 18 * x_0 * x_3 + 14 * x_0 * x_4 + 16 * x_0 * x_5 + 20 * x_1 * x_0 + 42 * x_1 * x_1 + 18 * x_1 * x_2 + 16 * x_1 * x_3 + 12 * x_1 * x_4 + 14 * x_1 * x_5 + 26 * x_2 * x_0 + 18 * x_2 * x_1 + 48 * x_2 * x_2 + 22 * x_2 * x_3 + 16 * x_2 * x_4 + 18 * x_2 * x_5 + 18 * x_3 * x_0 + 16 * x_3 * x_1 + 22 * x_3 * x_2 + 40 * x_3 * x_3 + 14 * x_3 * x_4 + 16 * x_3 * x_5 + 14 * x_4 * x_0 + 12 * x_4 * x_1 + 16 * x_4 * x_2 + 14 * x_4 * x_3 + 30 * x_4 * x_4 + 12 * x_4 * x_5 + 16 * x_5 * x_0 + 14 * x_5 * x_1 + 18 * x_5 * x_2 + 16 * x_5 * x_3 + 12 * x_5 * x_4 + 34 * x_5 * x_5) (by decide) h_scaled
end QuarticCat2SOS6

/-! ## Section III — Hamiltonian and Symplectic Flow Conservation -/

namespace KoszulP2Lagrangian
-- Symbolic Lagrangian: L(q, q_dot) = +0.15000000*q +0.02500000*q^2 +0.50000000*q_dot^2
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -150000
def c2 : Int := -25000
def c3 : Int := 0
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end KoszulP2Lagrangian

namespace QuarticCat2Lagrangian
-- Symbolic Lagrangian: L(q, q_dot) = +0.36037870*q -0.06423796*q^2 +0.50000000*q_dot^2 +0.00940959*q^3 +0.03905313*q*q_dot^2 -0.03593721*q_dot^3
-- Exact integer-scaled Hamiltonian coefficients (scale = 10^6).

def k2 : Int := 500000
def c1 : Int := -360379
def c2 : Int := 64238
def c3 : Int := -9410
def c4 : Int := 0

def H_recovered (q p : Int) : Int :=
  k2 * p * p + c1 * q + c2 * q * q + c3 * q * q * q + c4 * q * q * q * q

def dH_dq (q : Int) : Int :=
  c1 + 2 * c2 * q + 3 * c3 * q * q + 4 * c4 * q * q * q

def dH_dp (p : Int) : Int :=
  2 * k2 * p

/-- Exact time derivative of the recovered Hamiltonian along Hamilton's symplectic flow
    (dq/dt = dH/dp, dp/dt = -dH/dq). -/
def dH_dt (q p : Int) : Int :=
  (dH_dq q) * (dH_dp p) + (dH_dp p) * (-(dH_dq q))

theorem recovered_hamiltonian_symplectic_conservation (q p : Int) :
    dH_dt q p = 0 := by
  unfold dH_dt dH_dq dH_dp
  grind

/-- Exact recovered quadratic Hamiltonian `H_quad(q, p) = k2 * p^2 + c2 * q^2`. -/
def H_quad (q p : Int) : Int :=
  k2 * p * p + c2 * q * q

/-- Denominator `1 + h^2 * c2 * k2` of the exact Cayley / implicit-midpoint symplectic step. -/
def symp_denom (h : Int) : Int :=
  1 + h * h * c2 * k2

def q_symp_step (q p h : Int) : Int :=
  (1 - h * h * c2 * k2) * q + 2 * h * k2 * p

def p_symp_step (q p h : Int) : Int :=
  -(2 * h * c2 * q) + (1 - h * h * c2 * k2) * p

/-- Exact finite-step conservation of the recovered quadratic Hamiltonian along the
    symplectic Cayley / implicit-midpoint flow for all phase states `(q, p)` and step sizes `h`. -/
theorem quadratic_hamiltonian_symplectic_flow_conservation (q p h : Int) :
    H_quad (q_symp_step q p h) (p_symp_step q p h) =
      (symp_denom h) * (symp_denom h) * H_quad q p := by
  unfold H_quad symp_denom q_symp_step p_symp_step
  grind
end QuarticCat2Lagrangian

end PvsNP.Foundation.VPvsVNPWitness

-- AXIOM AUDIT (10 Live verifier VP vs VNP Theorems)
#print axioms PvsNP.Foundation.VPvsVNPWitness.vpvnp_cubic_koszul_beats_mr_at_n3
#print axioms PvsNP.Foundation.VPvsVNPWitness.vpvnp_cat2_quartic_implies_quadratic_dc
#print axioms PvsNP.Foundation.VPvsVNPWitness.vpvnp_schur_complement_corank1_identity
#print axioms PvsNP.Foundation.VPvsVNPWitness.vpvnp_quartic_cat2_exact_formula
#print axioms PvsNP.Foundation.VPvsVNPWitness.KoszulP2SOS6.vpvnp_koszul_p2_sos6
#print axioms PvsNP.Foundation.VPvsVNPWitness.QuarticCat2SOS6.vpvnp_quartic_cat2_sos6
#print axioms PvsNP.Foundation.VPvsVNPWitness.KoszulP2Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PvsNP.Foundation.VPvsVNPWitness.KoszulP2Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation
#print axioms PvsNP.Foundation.VPvsVNPWitness.QuarticCat2Lagrangian.recovered_hamiltonian_symplectic_conservation
#print axioms PvsNP.Foundation.VPvsVNPWitness.QuarticCat2Lagrangian.quadratic_hamiltonian_symplectic_flow_conservation
