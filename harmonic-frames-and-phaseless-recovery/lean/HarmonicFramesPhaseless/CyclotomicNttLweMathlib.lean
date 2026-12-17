import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.CyclotomicNttLwe

theorem kyber_primitive_256th_root_negacyclic : ((17 : ZMod 3329) ^ 128) = -1 := by
  aesop

theorem q12289_primitive_2048th_root_negacyclic : ((1945 : ZMod 12289) ^ 1024) = -1 := by
  aesop

theorem cooley_tukey_butterfly_inverse_even (u v w : ℝ) : (u + w * v) + (u - w * v) = 2 * u := by
  ring

theorem gentleman_sande_butterfly_inverse_odd (u v w wi : ℝ) (hw : w * wi = 1) : wi * ((u + w * v) - (u - w * v)) = 2 * v := by
  linear_combination (2 * v) * hw

theorem negacyclic_2pt_ntt_convolution_even (a0 a1 b0 b1 psi : ℝ) (hpsi : psi^2 = -1) : (a0 + a1 * psi) * (b0 + b1 * psi) + (a0 - a1 * psi) * (b0 - b1 * psi) = 2 * (a0 * b0 - a1 * b1) := by
  linear_combination (2 * a1 * b1) * hpsi

theorem negacyclic_2pt_ntt_convolution_odd (a0 a1 b0 b1 psi : ℝ) : (a0 + a1 * psi) * (b0 + b1 * psi) - (a0 - a1 * psi) * (b0 - b1 * psi) = 2 * psi * (a0 * b1 + a1 * b0) := by
  ring

theorem ring_lwe_decryption_bit0_margin (q e : ℝ) (hq : 0 < q) (hhi : e < q / 4) : e^2 < (e - q / 2)^2 := by
  nlinarith

theorem ring_lwe_decryption_bit1_margin (q e : ℝ) (hq : 0 < q) (hlo : -(q / 4) < e) : e^2 < (q / 2 + e)^2 := by
  nlinarith

theorem micciancio_peikert_gadget_inner_product (b d0 d1 d2 c : ℤ) : (d0 + b * d1 + b^2 * d2) * c = d0 * c + d1 * (b * c) + d2 * (b^2 * c) := by
  ring

theorem micciancio_peikert_gadget_norm_sq_bound (d0 d1 d2 d3 hb : ℝ) (h0 : d0^2 ≤ hb^2) (h1 : d1^2 ≤ hb^2) (h2 : d2^2 ≤ hb^2) (h3 : d3^2 ≤ hb^2) : d0^2 + d1^2 + d2^2 + d3^2 ≤ 4 * hb^2 := by
  nlinarith

theorem montgomery_reduction_exact_congruence (T m q R Rinv k t : ℤ) (hinv : R * Rinv - 1 = k * q) (hred : t * R = T + m * q) : t - T * Rinv = (m * Rinv - t * k) * q := by
  grind

theorem barrett_reduction_remainder_identity (x q k r : ℤ) (h : r = x - k * q) : x - r = k * q := by
  linear_combination -h

theorem canonical_embedding_parseval_2pt (u v : ℝ) : (u + v)^2 + (u - v)^2 = 2 * (u^2 + v^2) := by
  ring

theorem subgaussian_chernoff_exponent_has_deriv_at (s t : ℝ) : HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * s * u^2) (-s * t) t := by
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem ring_lwe_noise_budget_triangle_soundness (e1 e2 B1 B2 q : ℝ) (h1 : e1 ≤ B1) (h2 : e2 ≤ B2) (hsum : B1 + B2 < q / 4) : e1 + e2 < q / 4 := by
  nlinarith [sq_nonneg (e1 * B2 - e2 * B1)]

theorem false_cyclic_equals_negacyclic_conv : ¬ (∀ (a0 a1 b0 b1 : ℝ), 0 ≤ (a0 * b0 - a1 * b1) - (a0 * b0 + a1 * b1)) := by
  intro h
  have hcex := h (-2 : ℝ) (-2 : ℝ) (-2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-- Exact Kyber primitive 256th root `17^128 = -1` in `ZMod 3329`. -/
theorem kyber_zmod3329_negacyclic_root :
    ((17 : ZMod 3329) ^ 128) = (-1 : ZMod 3329) := by decide

/-- Exact `q = 12289` primitive 2048th root `1945^1024 = -1` in `ZMod 12289`. -/
theorem ntt_zmod12289_negacyclic_root :
    ((1945 : ZMod 12289) ^ 1024) = (-1 : ZMod 12289) := by decide

/-- Analytic `HasDerivAt` of sub-Gaussian Chernoff exponent `f(t) = t^2 / (2 * sigma^2)`. -/
theorem subgaussian_chernoff_exponent_hasDerivAt (t sigma : ℝ) (hs : sigma ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (2 * sigma ^ 2)) (t / sigma ^ 2) t := by
  have hp := (hasDerivAt_pow 2 t).div_const (2 * sigma ^ 2)
  refine hp.congr_deriv ?_
  have hs2 : sigma ^ 2 ≠ 0 := pow_ne_zero 2 hs
  field_simp
  norm_num

end HarmonicFramesPhaseless.CyclotomicNttLwe

#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.kyber_primitive_256th_root_negacyclic
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.q12289_primitive_2048th_root_negacyclic
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.cooley_tukey_butterfly_inverse_even
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.gentleman_sande_butterfly_inverse_odd
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.negacyclic_2pt_ntt_convolution_even
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.negacyclic_2pt_ntt_convolution_odd
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.ring_lwe_decryption_bit0_margin
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.ring_lwe_decryption_bit1_margin
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.micciancio_peikert_gadget_inner_product
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.micciancio_peikert_gadget_norm_sq_bound
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.montgomery_reduction_exact_congruence
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.barrett_reduction_remainder_identity
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.canonical_embedding_parseval_2pt
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.subgaussian_chernoff_exponent_has_deriv_at
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.ring_lwe_noise_budget_triangle_soundness
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.false_cyclic_equals_negacyclic_conv
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.kyber_zmod3329_negacyclic_root
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.ntt_zmod12289_negacyclic_root
#print axioms HarmonicFramesPhaseless.CyclotomicNttLwe.subgaussian_chernoff_exponent_hasDerivAt
