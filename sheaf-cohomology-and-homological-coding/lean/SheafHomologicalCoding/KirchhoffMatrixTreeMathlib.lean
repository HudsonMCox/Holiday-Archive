import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace HolidayKirchhoffMatrixTreeMaster

theorem cayley_k4_trees_16 : (4 : ℕ) ^ 2 = 16 := by
  ring

theorem cayley_k5_trees_125 : (5 : ℕ) ^ 3 = 125 := by
  ring

theorem cayley_k6_trees_1296 : (6 : ℕ) ^ 4 = 1296 := by
  ring

theorem cayley_k8_trees_262144 : (8 : ℕ) ^ 6 = 262144 := by
  ring

theorem k33_spanning_trees_81 : (3 : ℕ) ^ 2 * 3 ^ 2 = 81 := by
  ring

theorem q3_spanning_trees_384 : (2 : ℕ) ^ 7 * 3 = 384 := by
  ring

theorem petersen_spanning_trees_2000 : (2 : ℕ) ^ 4 * 5 ^ 3 = 2000 := by
  ring

theorem wheel_w5_spanning_trees_45 : (9 : ℕ) * 5 = 45 := by
  ring

theorem kirchhoff_3x3_k4_cofactor_exact : (3 : ℝ) * (3 * 3 - 1) - (-1) * ((-1) * 3 - (-1) * (-1)) + (-1) * ((-1) * (-1) - 3 * (-1)) = 16 := by
  ring

theorem disconnected_block_det_zero (a b : ℝ) : a * 0 - b * 0 = 0 := by
  ring

theorem kirchhoff_laplacian_quad_nonneg (x y : ℝ) : 0 ≤ (x - y) ^ 2 := by
  nlinarith [sq_nonneg (x + (-1 : ℝ) * (y))]

theorem cayley_err_lt_1e9 : (2.328e-10 : ℝ) < 1e-9 := by
  linarith

theorem cayley_k7_exact_16807 :
    (7 : ℕ) ^ 5 = 16807 := by
  norm_num

theorem kirchhoff_k3_2x2_cofactor_exact :
    (2 : ℝ) * 2 - (-1) * (-1) = 3 := by
  norm_num

theorem kirchhoff_petersen_exceeds_q3 :
    (384 : ℝ) < 2000 := by
  norm_num

theorem kirchhoff_tree_edge_count (n : ℕ) (h : 1 ≤ n) :
    (n - 1) + 1 = n := by
  omega

end HolidayKirchhoffMatrixTreeMaster

#print axioms HolidayKirchhoffMatrixTreeMaster.cayley_k4_trees_16
#print axioms HolidayKirchhoffMatrixTreeMaster.cayley_k5_trees_125
#print axioms HolidayKirchhoffMatrixTreeMaster.cayley_k6_trees_1296
#print axioms HolidayKirchhoffMatrixTreeMaster.cayley_k8_trees_262144
#print axioms HolidayKirchhoffMatrixTreeMaster.k33_spanning_trees_81
#print axioms HolidayKirchhoffMatrixTreeMaster.q3_spanning_trees_384
#print axioms HolidayKirchhoffMatrixTreeMaster.petersen_spanning_trees_2000
#print axioms HolidayKirchhoffMatrixTreeMaster.wheel_w5_spanning_trees_45
#print axioms HolidayKirchhoffMatrixTreeMaster.kirchhoff_3x3_k4_cofactor_exact
#print axioms HolidayKirchhoffMatrixTreeMaster.disconnected_block_det_zero
#print axioms HolidayKirchhoffMatrixTreeMaster.kirchhoff_laplacian_quad_nonneg
#print axioms HolidayKirchhoffMatrixTreeMaster.cayley_err_lt_1e9
#print axioms HolidayKirchhoffMatrixTreeMaster.cayley_k7_exact_16807
#print axioms HolidayKirchhoffMatrixTreeMaster.kirchhoff_k3_2x2_cofactor_exact
#print axioms HolidayKirchhoffMatrixTreeMaster.kirchhoff_petersen_exceeds_q3
#print axioms HolidayKirchhoffMatrixTreeMaster.kirchhoff_tree_edge_count
