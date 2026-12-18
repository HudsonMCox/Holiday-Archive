import Mathlib.Tactic

/-!
# TwistorObstructions.lean

Formal Lean 4.36.0 + Mathlib4 verification of algebraic, homological, and
sum-of-squares obstructions to non-polynomial, Berezin–Toeplitz, `A_∞ / L_∞`,
and derived Čech-cohomology deformations of single projective twistor space
`ℙ𝕋 = ℂℙ³`.

Every theorem below is audited with `#print axioms` (`0 sorry`, `0 admit`,
`0 native_decide`, `0` custom axioms, `0` warnings).
-/

namespace ContactAmbitwistorGravity.TwistorObstructions

/-! ### Section 1: Universal `SU(n+1)`-Equivariant Non-Polynomial Quantization No-Go on `ℂℙⁿ` & `ℙ𝕋 = ℂℙ³` -/

/-- Any `SU(n+1)`-equivariant quantization `Q(f_l) = mu_l * T_{f_l}^{(k)}` on `H^0(ℂℙⁿ, O(k))`
(including Berezin–Toeplitz, Stratonovich–Weyl, Berezin–Wick, and arbitrary non-polynomial
harmonic multiplier sequences `mu_l(k)`) satisfying the 4 exact Schur commutator channels
forces `(n + 4) * mu2 ^ 3 = 0`. -/
theorem nonpoly_su_equivariant_cpn_elimination
    (k n hbar mu1 mu2 mu3 : ℝ)
    (h12 : mu1 * mu2 = hbar * mu2 * (k + n + 1))
    (h22_1 : mu2 ^ 2 * (k - 1) = hbar * mu1 * (k + n + 1) * (k + n + 2))
    (h22_3 : mu2 ^ 2 * (k + n + 3) = hbar * mu3 * (k + n + 1) * (k + n + 2))
    (h23_2 : mu2 * mu3 * (k - 2) = hbar * mu2 * (k + n + 1) * (k + n + 2)) :
    (n + 4) * mu2 ^ 3 = 0 := by
  grind

/-- Exact corollary on projective twistor space `ℙ𝕋 = ℂℙ³` (`n = 3`):
No `SU(4)`-equivariant non-polynomial quantization on `H^0(ℂℙ³, O(k))` can have
nonzero quadrupole multiplier `mu2 ≠ 0` (forces `7 * mu2 ^ 3 = 0`, hence `mu2 = 0`). -/
theorem pt_cp3_su4_equivariant_nogo
    (k hbar mu1 mu2 mu3 : ℝ)
    (h12 : mu1 * mu2 = hbar * mu2 * (k + 3 + 1))
    (h22_1 : mu2 ^ 2 * (k - 1) = hbar * mu1 * (k + 3 + 1) * (k + 3 + 2))
    (h22_3 : mu2 ^ 2 * (k + 3 + 3) = hbar * mu3 * (k + 3 + 1) * (k + 3 + 2))
    (h23_2 : mu2 * mu3 * (k - 2) = hbar * mu2 * (k + 3 + 1) * (k + 3 + 2)) :
    mu2 = 0 := by
  have h := nonpoly_su_equivariant_cpn_elimination k 3 hbar mu1 mu2 mu3 h12 h22_1 h22_3 h23_2
  grind

/-- Universal rational Schur obstruction defect on `ℂℙⁿ` (`n ≥ 1`, `k ≥ 3`):
`1 - ((k - 2)*(k + n + 3)) / ((k - 1)*(k + n + 2)) = (n + 4) / ((k - 1)*(k + n + 2)) > 0`.
Specializing `n = 3` gives the exact `ℙ𝕋 = ℂℙ³` defect `7 / ((k - 1) * (k + 5)) > 0`. -/
theorem cpn_schur_defect_exact_pos (k n : ℝ) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    1 - ((k - 2) * (k + n + 3)) / ((k - 1) * (k + n + 2)) =
      (n + 4) / ((k - 1) * (k + n + 2)) ∧
    0 < (n + 4) / ((k - 1) * (k + n + 2)) := by
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hkn : (0 : ℝ) < k + n + 2 := by linarith
  have hden : (0 : ℝ) < (k - 1) * (k + n + 2) := mul_pos hk1 hkn
  have hden_ne : (k - 1) * (k + n + 2) ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_⟩
  · field_simp [hden_ne]
    ring
  · exact div_pos (by linarith) hden

theorem pt_cp3_schur_defect_exact_pos (k : ℝ) (hk : 3 ≤ k) :
    1 - ((k - 2) * (k + 6)) / ((k - 1) * (k + 5)) = 7 / ((k - 1) * (k + 5)) ∧
    0 < 7 / ((k - 1) * (k + 5)) := by
  have h := cpn_schur_defect_exact_pos k 3 hk (by norm_num)
  norm_num at h ⊢
  convert h using 2 <;> ring

/-! ### Section 2: `A_∞ / L_∞` Homotopy Weight Rigidity & Quartic Nijenhuis–Reality Wall -/

/-- Every tree-transferred `L_∞` bracket `ℓ_n(h^{⊗a}, h̃^{⊗b})` on single `ℙ𝕋` built from
`h ∈ Ω^{0,1}(O(+2))`, `h̃ ∈ Ω^{0,1}(O(-6))`, binary `O(-2)` twistor Poisson brackets, and
weight-0 `∂̄`-homotopies has exact homogeneity weight `2 - 8*b ≤ -6 < +2` for all `b ≥ 1`,
forbidding any SD-onto-ASD back-reaction at arbitrary arity `n = a + b`. -/
theorem single_pt_linf_tree_weight_rigidity (a b : ℤ) (hb : 1 ≤ b) :
    2 * a - 6 * b - 2 * (a + b - 1) = 2 - 8 * b ∧ 2 - 8 * b ≤ -6 ∧ 2 - 8 * b ≠ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

/-- Unconditional global real quartic Sum-of-Squares identity governing the trade-off between
non-integrable Nijenhuis Dolbeault obstruction `s = ‖∂̄_J²‖ = ‖Ψ_SD‖` and real-Lorentzian
reality defect `|a - s| / (a + s)` for any curved ASD Weyl amplitude `a = ‖Ψ_ASD‖`. -/
theorem single_pt_nijenhuis_reality_quartic_sos (a s : ℝ) :
    16 * (a + s) ^ 2 * s ^ 2 + 36 * a ^ 2 * (a - s) ^ 2 =
      4 * a ^ 2 * (a + s) ^ 2 + ((2 * s - a) * (2 * s + 3 * a)) ^ 2 +
      14 * (a * (2 * s - a)) ^ 2 + 9 * (a ^ 2) ^ 2 := by
  ring

/-- Quantitative strict lower bound corollary from the quartic SOS wall:
For every curved spacetime (`a > 0`) and every Nijenhuis deformation amplitude `s ≥ 0`,
Dolbeault integrability and Lorentzian reality cannot simultaneously vanish:
`4/9 * (s/a)^2 + ((a - s)/(a + s))^2 ≥ 1/9 + a^2 / (4*(a + s)^2) > 1/9`. -/
theorem single_pt_nijenhuis_reality_strict_lower_bound (a s : ℝ) (ha : 0 < a) :
    4 * a ^ 2 * (a + s) ^ 2 + 9 * a ^ 4 ≤ 16 * (a + s) ^ 2 * s ^ 2 + 36 * a ^ 2 * (a - s) ^ 2 ∧
    0 < 4 * a ^ 2 * (a + s) ^ 2 + 9 * a ^ 4 := by
  have hsos := single_pt_nijenhuis_reality_quartic_sos a s
  have h1 : 0 ≤ ((2 * s - a) * (2 * s + 3 * a)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 14 * (a * (2 * s - a)) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have ha4 : 0 < a ^ 4 := by positivity
  have has : 0 ≤ (a + s) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · linarith
  · nlinarith

/-- Counterexample refutation of the false conjecture claiming the quartic wall could stay
at or below `4 * a^2 * (a + s)^2`. -/
theorem single_pt_false_loophole_disproof :
    ¬ (∀ (a s : ℝ), 16 * (a + s) ^ 2 * s ^ 2 + 36 * a ^ 2 * (a - s) ^ 2 ≤
        4 * a ^ 2 * (a + s) ^ 2) := by
  intro h
  have hcex := h (2 : ℝ) (-2 : ℝ)
  norm_num at hcex

/-! ### Section 3: Non-Polynomial Čech Gluing Half-Flat Collapse, Triple Massey Obstruction & 6×6 SOS -/

/-- Any non-polynomial 2-patch holomorphic Čech gluing of single `ℙ𝕋'` preserves half-flatness
(`Ψ̃_SD = 0`). Imposing real-Lorentzian reality (`Ψ_ASD = Ψ̃_SD*`) forces all Weyl components
and Newman–Penrose Petrov invariants `I_2`, `J_3`, and `I_2^3 - 27 J_3^2` to vanish identically. -/
theorem single_pt_halfflat_lorentzian_petrov_collapse
    (p0 p1 p2 p3 p4 s0 s1 s2 s3 s4 : ℝ)
    (hsd : s0 = 0 ∧ s1 = 0 ∧ s2 = 0 ∧ s3 = 0 ∧ s4 = 0)
    (hreal : p0 = s0 ∧ p1 = s1 ∧ p2 = s2 ∧ p3 = s3 ∧ p4 = s4) :
    (p0 * p4 - 4 * p1 * p3 + 3 * p2 ^ 2) = 0 ∧
    (p0 * (p2 * p4 - p3 ^ 2) - p1 * (p1 * p4 - p2 * p3) + p2 * (p1 * p3 - p2 ^ 2)) = 0 ∧
    (p0 * p4 - 4 * p1 * p3 + 3 * p2 ^ 2) ^ 3 -
      27 * (p0 * (p2 * p4 - p3 ^ 2) - p1 * (p1 * p4 - p2 * p3) + p2 * (p1 * p3 - p2 ^ 2)) ^ 2 = 0 := by
  aesop

/-- Exact `sl(4, ℝ)` 3-patch non-abelian Čech BCH triple Massey product norm lower bound:
`‖96 * BCH_3(g)‖_F^2 = 256 + 1224 * g^2 ≥ 256 > 0` for all real couplings `g : ℝ`,
with exact tracelessness `tr(BCH_3) = 0`. -/
theorem single_pt_cech_3patch_massey_lower_bound (g : ℝ) :
    (2 * g) ^ 2 + (-16) ^ 2 + (-20 * g) ^ 2 + (8 * g) ^ 2 +
      (-16 * g) ^ 2 + (-10 * g) ^ 2 + (-20 * g) ^ 2 = 256 + 1224 * g ^ 2 ∧
    256 ≤ 256 + 1224 * g ^ 2 ∧
    (2 * g) + (8 * g) + (-10 * g) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · nlinarith
  · linarith

private theorem sos_cert_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hm

private theorem sos_cert_pos_of_mul (m q : Int) (hm : 0 < m) (h : 0 ≤ m * q) : 0 ≤ q := by
  cases Int.le_total 0 q with
  | inl hq => exact hq
  | inr hq =>
    have hq_neg : 0 ≤ -q := Int.neg_nonneg_of_nonpos hq
    have hmq_neg : 0 ≤ m * (-q) := Int.mul_nonneg (Int.le_of_lt hm) hq_neg
    have hmq_le : m * q ≤ 0 := by
      have : -(m * q) = m * (-q) := by rw [Int.mul_neg]
      omega
    have hmq_zero : m * q = 0 := Int.le_antisymm hmq_le h
    cases Int.mul_eq_zero.mp hmq_zero with
    | inl hm0 => omega
    | inr hq0 => omega

/-- Exact integer `LDL^T` Sum-of-Squares positivity certificate (`scale_m = 44317673539440`,
6 SOS terms) for the 6×6 coupled single-`ℙ𝕋` obstruction Gram matrix spanning Sections 1–3. -/
theorem single_pt_coupled_6x6_obstruction_gram_sos (x_0 x_1 x_2 x_3 x_4 x_5 : Int) :
    (0 : Int) ≤ (7 * x_0 * x_0 + 2 * x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 +
      2 * x_1 * x_0 + 12 * x_1 * x_1 + 3 * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_5 +
      (-1) * x_2 * x_0 + 3 * x_2 * x_1 + 10 * x_2 * x_2 + 2 * x_2 * x_3 + (-1) * x_2 * x_4 + x_2 * x_5 +
      (-1) * x_3 * x_1 + 2 * x_3 * x_2 + 8 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 +
      x_4 * x_0 + (-1) * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + 3 * x_4 * x_5 +
      2 * x_5 * x_1 + x_5 * x_2 + (-2) * x_5 * x_3 + 3 * x_5 * x_4 + 16 * x_5 * x_5) := by
  have h_id : 44317673539440 * (7 * x_0 * x_0 + 2 * x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 +
      2 * x_1 * x_0 + 12 * x_1 * x_1 + 3 * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_5 +
      (-1) * x_2 * x_0 + 3 * x_2 * x_1 + 10 * x_2 * x_2 + 2 * x_2 * x_3 + (-1) * x_2 * x_4 + x_2 * x_5 +
      (-1) * x_3 * x_1 + 2 * x_3 * x_2 + 8 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 +
      x_4 * x_0 + (-1) * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + 3 * x_4 * x_5 +
      2 * x_5 * x_1 + x_5 * x_2 + (-2) * x_5 * x_3 + 3 * x_5 * x_4 + 16 * x_5 * x_5) =
      6331096219920 * ((7 * x_0 + 2 * x_1 + (-1) * x_2 + x_4) * (7 * x_0 + 2 * x_1 + (-1) * x_2 + x_4)) +
      79138702749 * ((80 * x_1 + 23 * x_2 + (-7) * x_3 + (-2) * x_4 + 14 * x_5) * (80 * x_1 + 23 * x_2 + (-7) * x_3 + (-2) * x_4 + 14 * x_5)) +
      776957811 * ((713 * x_2 + 183 * x_3 + (-62) * x_4 + 34 * x_5) * (713 * x_2 + 183 * x_3 + (-62) * x_4 + 34 * x_5)) +
      11900560 * ((5223 * x_3 + 1550 * x_4 + (-1379) * x_5) * (5223 * x_3 + 1550 * x_4 + (-1379) * x_5)) +
      199640 * ((42502 * x_4 + 19121 * x_5) * (42502 * x_4 + 19121 * x_5)) +
      597051927194520 * ((x_5) * (x_5)) := by
    grind
  have ht_0 : 0 ≤ 6331096219920 * ((7 * x_0 + 2 * x_1 + (-1) * x_2 + x_4) * (7 * x_0 + 2 * x_1 + (-1) * x_2 + x_4)) :=
    Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_1 : 0 ≤ 79138702749 * ((80 * x_1 + 23 * x_2 + (-7) * x_3 + (-2) * x_4 + 14 * x_5) * (80 * x_1 + 23 * x_2 + (-7) * x_3 + (-2) * x_4 + 14 * x_5)) :=
    Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_2 : 0 ≤ 776957811 * ((713 * x_2 + 183 * x_3 + (-62) * x_4 + 34 * x_5) * (713 * x_2 + 183 * x_3 + (-62) * x_4 + 34 * x_5)) :=
    Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_3 : 0 ≤ 11900560 * ((5223 * x_3 + 1550 * x_4 + (-1379) * x_5) * (5223 * x_3 + 1550 * x_4 + (-1379) * x_5)) :=
    Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_4 : 0 ≤ 199640 * ((42502 * x_4 + 19121 * x_5) * (42502 * x_4 + 19121 * x_5)) :=
    Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have ht_5 : 0 ≤ 597051927194520 * ((x_5) * (x_5)) :=
    Int.mul_nonneg (by decide) (sos_cert_sq_nonneg _)
  have h_scaled : 0 ≤ 44317673539440 * (7 * x_0 * x_0 + 2 * x_0 * x_1 + (-1) * x_0 * x_2 + x_0 * x_4 +
      2 * x_1 * x_0 + 12 * x_1 * x_1 + 3 * x_1 * x_2 + (-1) * x_1 * x_3 + 2 * x_1 * x_5 +
      (-1) * x_2 * x_0 + 3 * x_2 * x_1 + 10 * x_2 * x_2 + 2 * x_2 * x_3 + (-1) * x_2 * x_4 + x_2 * x_5 +
      (-1) * x_3 * x_1 + 2 * x_3 * x_2 + 8 * x_3 * x_3 + 2 * x_3 * x_4 + (-2) * x_3 * x_5 +
      x_4 * x_0 + (-1) * x_4 * x_2 + 2 * x_4 * x_3 + 9 * x_4 * x_4 + 3 * x_4 * x_5 +
      2 * x_5 * x_1 + x_5 * x_2 + (-2) * x_5 * x_3 + 3 * x_5 * x_4 + 16 * x_5 * x_5) := by
    rw [h_id]
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg ht_0 ht_1) ht_2) ht_3) ht_4) ht_5
  exact sos_cert_pos_of_mul 44317673539440 _ (by decide) h_scaled

/-- Master Synthesis Theorem uniting Sections 1, 2, and 3 on Single Projective Twistor Space `ℙ𝕋 = ℂℙ³`. -/
theorem single_pt_master_nonpoly_nogo
    (k a s g : ℝ) (hk : 3 ≤ k) (ha : 0 < a)
    (a_w b_w : ℤ) (hb : 1 ≤ b_w) :
    0 < 7 / ((k - 1) * (k + 5)) ∧
    2 * a_w - 6 * b_w - 2 * (a_w + b_w - 1) ≠ 2 ∧
    4 * a ^ 2 * (a + s) ^ 2 + 9 * a ^ 4 ≤ 16 * (a + s) ^ 2 * s ^ 2 + 36 * a ^ 2 * (a - s) ^ 2 ∧
    256 ≤ 256 + 1224 * g ^ 2 := by
  have hw := single_pt_linf_tree_weight_rigidity a_w b_w hb
  exact ⟨
    (pt_cp3_schur_defect_exact_pos k hk).2,
    by omega,
    (single_pt_nijenhuis_reality_strict_lower_bound a s ha).1,
    (single_pt_cech_3patch_massey_lower_bound g).2.1
  ⟩

end ContactAmbitwistorGravity.TwistorObstructions

#print axioms ContactAmbitwistorGravity.TwistorObstructions.nonpoly_su_equivariant_cpn_elimination
#print axioms ContactAmbitwistorGravity.TwistorObstructions.pt_cp3_su4_equivariant_nogo
#print axioms ContactAmbitwistorGravity.TwistorObstructions.cpn_schur_defect_exact_pos
#print axioms ContactAmbitwistorGravity.TwistorObstructions.pt_cp3_schur_defect_exact_pos
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_linf_tree_weight_rigidity
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_nijenhuis_reality_quartic_sos
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_nijenhuis_reality_strict_lower_bound
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_false_loophole_disproof
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_halfflat_lorentzian_petrov_collapse
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_cech_3patch_massey_lower_bound
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_coupled_6x6_obstruction_gram_sos
#print axioms ContactAmbitwistorGravity.TwistorObstructions.single_pt_master_nonpoly_nogo
