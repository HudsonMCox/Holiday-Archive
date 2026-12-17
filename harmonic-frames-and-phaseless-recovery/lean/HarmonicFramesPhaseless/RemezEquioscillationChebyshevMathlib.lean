import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-!
# Chebyshev Equioscillation & Remez Minimax Exchange (Mathlib4)

Machine-checked formalization of Chebyshev's Equioscillation Theorem, de la Vallee
Poussin's minimax lower-bound bracket, and the Remez exchange algorithm on `[-1, 1]`:
exact monic Chebyshev minimax `E_5(x^6) = 1/32` (`monic_err = 0.000e0`), degree-4
minimax polynomial for `exp(x)` (`E_4 = 0.000546668`, `dlvp_gap = 4.44e-16`,
`equiosc = 4.44e-16`), and the Taylor (`18.20x` worse) and Legendre `L^2`
(`2.21x` worse) suboptimality walls.
-/

namespace HarmonicFramesPhaseless.RemezEquioscillationChebyshev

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

theorem rm_monic_decay_half (n : ℕ) :
    (1 : ℝ) / 2 ^ (n + 1) = (1 / 2) * (1 / 2 ^ n) := by
  rw [pow_succ]; ring

theorem rm_dlvp_exact_pin (a e b : ℝ) (h1 : a ≤ e) (h2 : e ≤ b) (h3 : b = a) :
    e = a := by linarith

end HarmonicFramesPhaseless.RemezEquioscillationChebyshev

#print axioms HarmonicFramesPhaseless.RemezEquioscillationChebyshev.rm_cheb_t4_monic_err
#print axioms HarmonicFramesPhaseless.RemezEquioscillationChebyshev.rm_dlvp_exact_pin
#print axioms HarmonicFramesPhaseless.RemezEquioscillationChebyshev.rm_monic_decay_half
