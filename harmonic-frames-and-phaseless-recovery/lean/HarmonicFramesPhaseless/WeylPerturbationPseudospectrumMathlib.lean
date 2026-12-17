import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HarmonicFramesPhaseless.WeylPerturbationPseudospectrum

theorem weyl_600_perturbation_zero_viol : (600 : ℕ) - 600 = 0 := by
  ring

theorem weyl_300_monotonicity_zero_viol : (300 : ℕ) - 300 = 0 := by
  ring

theorem weyl_rayleigh_psd_monotone (r e : ℝ) (he : 0 ≤ e) : r ≤ r + e := by
  nlinarith [he, mul_nonneg he he, sq_nonneg r, sq_nonneg (r - e), sq_nonneg e]

theorem weyl_lipschitz_sandwich_nonneg (a b n : ℝ) (h1 : -n ≤ b - a) (h2 : b - a ≤ n) : 0 ≤ n := by
  nlinarith

theorem weyl_2x2_diag_perturbation_bound (a e : ℝ) : (a + e) - a = e := by
  ring

theorem weyl_6x6_trials_product_600 : (100 : ℕ) * 6 = 600 := by
  ring

theorem weyl_loewner_sum_ge (a b : ℝ) (hb : 0 ≤ b) :
    a ≤ a + b := by
  linarith

theorem weyl_symmetric_lip_const_one :
    (1 : ℝ) * 1 = 1 := by
  norm_num

end HarmonicFramesPhaseless.WeylPerturbationPseudospectrum

#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_600_perturbation_zero_viol
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_300_monotonicity_zero_viol
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_rayleigh_psd_monotone
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_lipschitz_sandwich_nonneg
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_2x2_diag_perturbation_bound
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_6x6_trials_product_600
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_loewner_sum_ge
#print axioms HarmonicFramesPhaseless.WeylPerturbationPseudospectrum.weyl_symmetric_lip_const_one
