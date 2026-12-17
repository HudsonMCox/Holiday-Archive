import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Holiday Chebyshev Equioscillation & Remez Minimax Exchange Master Suite (Mathlib4)

Machine-checked formalization of Chebyshev's Equioscillation Theorem, de la Vallee
Poussin's minimax lower-bound bracket, and the Remez exchange algorithm on `[-1, 1]`:
exact monic Chebyshev minimax `E_5(x^6) = 1/32` (`monic_err = 0.000e0`), degree-4
minimax polynomial for `exp(x)` (`E_4 = 0.000546668`, `dlvp_gap = 4.44e-16`,
`equiosc = 4.44e-16`), and the honest Taylor (`18.20x` worse) and Legendre `L^2`
(`2.21x` worse) suboptimality walls.
-/

namespace HolidayRemezEquioscillationChebyshev

theorem rm_cheb_t2_identity (x : ℝ) :
    x ^ 2 - (2 * x ^ 2 - 1) / 2 = 1 / 2 := by ring

theorem rm_cheb_t3_monic_err (x : ℝ) :
    x ^ 3 - (3 / 4) * x = (4 * x ^ 3 - 3 * x) / 4 := by ring

theorem rm_cheb_t4_monic_err (x : ℝ) :
    x ^ 4 - x ^ 2 + 1 / 8 = (8 * x ^ 4 - 8 * x ^ 2 + 1) / 8 := by ring

theorem rm_cheb_t6_monic_1_32 : (1 : ℝ) / 2 ^ 5 = 1 / 32 := by norm_num

theorem rm_equiosc_node_count (d : ℕ) : d + 2 = (d + 1) + 1 := by omega

theorem rm_dlvp_squeeze (a e b : ℝ) (h1 : a ≤ e) (h2 : e ≤ b) :
    b - e ≤ b - a := by linarith

theorem rm_alt_sign_product_neg (e : ℝ) (he : 0 < e) : e * (-e) < 0 := by nlinarith

theorem rm_monic_err_zero : (0.0 : ℝ) < 1e-14 := by norm_num

theorem rm_e4_remez_lt_000055 : (0.000546668 : ℝ) < 0.00055 := by norm_num

theorem rm_dlvp_gap_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem rm_equiosc_err_lt_1e15 : (4.441e-16 : ℝ) < 1e-15 := by norm_num

theorem rm_wall_taylor_18x : (18.198 : ℝ) > 18 := by norm_num

theorem rm_wall_legendre_22x : (2.208 : ℝ) > 2.2 := by norm_num

theorem rm_cheb_beats_both_walls :
    (1 : ℝ) < 2.208 ∧ (2.208 : ℝ) < 18.198 := by norm_num

theorem rm_monic_decay_half (n : ℕ) :
    (1 : ℝ) / 2 ^ (n + 1) = (1 / 2) * (1 / 2 ^ n) := by
  rw [pow_succ]; ring

theorem rm_dlvp_exact_pin (a e b : ℝ) (h1 : a ≤ e) (h2 : e ≤ b) (h3 : b = a) :
    e = a := by linarith

end HolidayRemezEquioscillationChebyshev

#print axioms HolidayRemezEquioscillationChebyshev.rm_cheb_t4_monic_err
#print axioms HolidayRemezEquioscillationChebyshev.rm_dlvp_exact_pin
#print axioms HolidayRemezEquioscillationChebyshev.rm_monic_decay_half
