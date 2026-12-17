import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SheafHomologicalCoding.TutteDeletionContractionMatroid

theorem tdc_k4_self_dual_poly (x y : ℤ) : x ^ 3 + 3 * x ^ 2 + 2 * x + 4 * x * y + 2 * y + 3 * y ^ 2 + y ^ 3 = y ^ 3 + 3 * y ^ 2 + 2 * y + 4 * y * x + 2 * x + 3 * x ^ 2 + x ^ 3 := by
  ring

theorem tdc_k4_cayley_trees_16 : (1 : ℤ) ^ 3 + 3 * 1 ^ 2 + 2 * 1 + 4 * 1 * 1 + 2 * 1 + 3 * 1 ^ 2 + 1 ^ 3 = 16 := by
  ring

theorem tdc_k4_forests_38 : (2 : ℤ) ^ 3 + 3 * 2 ^ 2 + 2 * 2 + 4 * 2 * 1 + 2 * 1 + 3 * 1 ^ 2 + 1 ^ 3 = 38 := by
  ring

theorem tdc_k4_subsets_64 : (2 : ℤ) ^ 3 + 3 * 2 ^ 2 + 2 * 2 + 4 * 2 * 2 + 2 * 2 + 3 * 2 ^ 2 + 2 ^ 3 = 64 := by
  ring

theorem tdc_k4_acyclic_24 : (2 : ℤ) ^ 3 + 3 * 2 ^ 2 + 2 * 2 = 24 := by
  ring

theorem tdc_k4_chrom_3_zero : -3 * ((-2 : ℤ) ^ 3 + 3 * (-2) ^ 2 + 2 * (-2)) = 0 := by
  ring

theorem tdc_k4_chrom_4_24 : -4 * ((-3 : ℤ) ^ 3 + 3 * (-3) ^ 2 + 2 * (-3)) = 24 := by
  ring

theorem tdc_k4_chrom_5_120 : -5 * ((-4 : ℤ) ^ 3 + 3 * (-4) ^ 2 + 2 * (-4)) = 120 := by
  ring

theorem tdc_wall_bridge_p4_err_9 : (3 : ℤ) ^ 3 - 2 * 3 ^ 2 = 9 := by
  ring

theorem tdc_wall_diamond_non_selfdual_10 : (24 : ℤ) - 14 = 10 := by
  ring

theorem tdc_k4_chrom_factor (k : ℤ) : -k * ((1 - k) ^ 3 + 3 * (1 - k) ^ 2 + 2 * (1 - k)) = k * (k - 1) * (k - 2) * (k - 3) := by
  ring

theorem tdc_diamond_conn_14 : (1 : ℤ) + 5 + 8 = 14 := by
  ring

theorem tdc_k4_cayley_4_sq : (4 : ℤ) ^ 2 = 16 := by norm_num

theorem tdc_k4_subsets_2_pow_6 : (2 : ℤ) ^ 6 = 64 := by norm_num

theorem tdc_p4_exact_x3_27 : (3 : ℤ) ^ 3 = 27 := by norm_num

theorem tdc_diamond_gap_pos : (0 : ℤ) < 24 - 14 := by norm_num

end SheafHomologicalCoding.TutteDeletionContractionMatroid

#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_self_dual_poly
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_cayley_trees_16
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_forests_38
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_subsets_64
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_acyclic_24
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_chrom_3_zero
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_chrom_4_24
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_chrom_5_120
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_wall_bridge_p4_err_9
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_wall_diamond_non_selfdual_10
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_chrom_factor
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_diamond_conn_14
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_cayley_4_sq
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_k4_subsets_2_pow_6
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_p4_exact_x3_27
#print axioms SheafHomologicalCoding.TutteDeletionContractionMatroid.tdc_diamond_gap_pos
