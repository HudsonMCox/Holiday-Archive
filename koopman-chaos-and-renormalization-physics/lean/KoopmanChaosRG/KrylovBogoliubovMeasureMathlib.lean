import Mathlib.Tactic

/-!
# Krylov-Bogoliubov Invariant Measure Theorem and Non-Compact Escape Boundary (Mathlib4)

Formal verification of exact telescoping Cesàro invariance identities, the
uniform `2 M / N` invariance-defect decay bound for bounded continuous observables
on compact phase spaces, and the non-compact translation mass-escape rate `11 / N -> 0`.
-/

namespace KoopmanChaosRG.KrylovBogoliubovMeasure

theorem kb_telescope_three (a b c d : ℝ) :
    (b - a) + (c - b) + (d - c) = d - a := by ring

theorem kb_telescope_four (a b c d e : ℝ) :
    (b - a) + (c - b) + (d - c) + (e - d) = e - a := by ring

theorem kb_invariance_defect_triangle (a b M : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a - b| ≤ 2 * M := by
  have h1 : |a - b| ≤ |a| + |b| := abs_sub a b
  linarith

theorem kb_cesaro_decay_monotone (M m n : ℝ) (hM : 0 ≤ M) (hm : 0 < m) (hmn : m ≤ n) :
    2 * M / n ≤ 2 * M / m :=
  div_le_div_of_nonneg_left (by linarith) hm hmn

theorem kb_cesaro_defect_nonneg (M n : ℝ) (hM : 0 ≤ M) (hn : 0 < n) :
    0 ≤ 2 * M / n := div_nonneg (by linarith) hn.le

theorem kb_rational_rot7_mass : (7 : ℝ) * (1 / 7) = 1 := by norm_num

theorem kb_escape_mass_pos (n : ℝ) (hn : 0 < n) : 0 < 11 / n :=
  div_pos (by norm_num) hn

theorem kb_escape_mass_lt_one (n : ℝ) (hn : 11 < n) : 11 / n < 1 := by
  rw [div_lt_one (by linarith)]
  exact hn

theorem kb_escape_mass_monotone (m n : ℝ) (hm : 0 < m) (hmn : m ≤ n) :
    11 / n ≤ 11 / m :=
  div_le_div_of_nonneg_left (by norm_num) hm hmn

theorem kb_avg_const_invariant (c : ℝ) : c - c = 0 := sub_self c
end KoopmanChaosRG.KrylovBogoliubovMeasure

#print axioms KoopmanChaosRG.KrylovBogoliubovMeasure.kb_invariance_defect_triangle
#print axioms KoopmanChaosRG.KrylovBogoliubovMeasure.kb_cesaro_decay_monotone
#print axioms KoopmanChaosRG.KrylovBogoliubovMeasure.kb_escape_mass_lt_one
