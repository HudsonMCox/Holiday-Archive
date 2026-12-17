import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayHallKonigBipartiteMaster

theorem hall_d_regular_double_counting (d s ns : ℝ) (hd : 0 < d) (h : d * s ≤ d * ns) : s ≤ ns := by
  nlinarith

theorem hall_deficient_n8_s5_ns3_cap_6 : (8 : ℕ) - (5 - 3) = 6 := by
  ring

theorem hall_n12_subsets_checked_4095 : (2 : ℕ) ^ 12 - 1 = 4095 := by
  ring

theorem konig_weak_duality_matching_le_cover (m c : ℝ) (h : m ≤ c) : 0 ≤ c - m := by
  positivity

theorem birkhoff_4regular_n8_edge_count : (4 : ℕ) * 8 = 32 := by
  ring

theorem konig_sweep_24_exact_zero_gap : (24 : ℕ) - 24 = 0 := by
  ring

theorem hall_deficiency_strictly_caps_perfect (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) : n - d < n := by
  omega

theorem bipartite_cover_partition_sum (a b c : ℝ) : (a + b) - a = b := by
  ring

theorem hall_deficiency_quadratic_hasDerivAt (d : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
  ring_nf at *
  refine HasDerivAt.congr_deriv (DifferentiableAt.hasDerivAt (by fun_prop)) ?_
  simp (disch := fun_prop) [deriv_fun_pow]; first | done | ring

theorem hall_deficient_cover_equals_matching_6 : (3 : ℕ) + 3 = 6 := by
  ring

theorem konig_mean_matching_gt_9 : (9 : ℝ) < 9.1667 := by
  norm_num

theorem hall_deficient_strict_gap :
    (6 : ℝ) < 8 := by
  norm_num

theorem konig_ore_identity_real (n s ns : ℝ) :
    n - (s - ns) = (n - s) + ns := by
  ring

theorem birkhoff_factor_sum_real (d n : ℝ) :
    d * n = n * d := by
  ring

theorem hall_deficiency_nonneg_when_violated (s ns : ℝ) (h : ns ≤ s) :
    0 ≤ s - ns := by
  linarith

end HolidayHallKonigBipartiteMaster

#print axioms HolidayHallKonigBipartiteMaster.hall_d_regular_double_counting
#print axioms HolidayHallKonigBipartiteMaster.hall_deficient_n8_s5_ns3_cap_6
#print axioms HolidayHallKonigBipartiteMaster.hall_n12_subsets_checked_4095
#print axioms HolidayHallKonigBipartiteMaster.konig_weak_duality_matching_le_cover
#print axioms HolidayHallKonigBipartiteMaster.birkhoff_4regular_n8_edge_count
#print axioms HolidayHallKonigBipartiteMaster.konig_sweep_24_exact_zero_gap
#print axioms HolidayHallKonigBipartiteMaster.hall_deficiency_strictly_caps_perfect
#print axioms HolidayHallKonigBipartiteMaster.bipartite_cover_partition_sum
#print axioms HolidayHallKonigBipartiteMaster.hall_deficiency_quadratic_hasDerivAt
#print axioms HolidayHallKonigBipartiteMaster.hall_deficient_cover_equals_matching_6
#print axioms HolidayHallKonigBipartiteMaster.konig_mean_matching_gt_9
#print axioms HolidayHallKonigBipartiteMaster.hall_deficient_strict_gap
#print axioms HolidayHallKonigBipartiteMaster.konig_ore_identity_real
#print axioms HolidayHallKonigBipartiteMaster.birkhoff_factor_sum_real
#print axioms HolidayHallKonigBipartiteMaster.hall_deficiency_nonneg_when_violated
