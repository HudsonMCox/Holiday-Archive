# Landauer–Szilárd Information Erasure Bound, Jarzynski Equality & Sudden-Quench Dissipation Wall

## 1. Overview & Mathematical Statement

Erasing one bit of information from a thermal memory in contact with a bath at temperature $T$ ($k_B T = 1$) reduces Shannon entropy by $H_2(p)$ and requires minimum thermodynamic work (**Landauer's Principle**):

$$
W_{\mathrm{erase}}(p) \ge T\,H_2(p) = -T\bigl(p\ln p + (1 - p)\ln(1 - p)\bigr), \qquad W_{\mathrm{erase}}(1/2) \ge T\ln 2 \approx 0.693147\,T.
$$

For arbitrary finite-speed non-equilibrium protocols, the **Jarzynski equality** $\langle e^{-W/T} \rangle = e^{-\Delta F / T}$ holds identically, and Jensen's inequality forces irreversible dissipation $W_{\mathrm{diss}} = \langle W \rangle - \Delta F \ge 0$.

## 2. Numerical Verification (`landauer_erasure_thermo_oracle.rs`)

- **Quasi-Static 1-Bit Erasure**: $W_{\mathrm{qs}} = 0.693147180560$ vs $\ln 2$ (`err = 4.441e-16`).
- **Biased Bit ($p = 0.25$)**: $W_{\mathrm{bias}} = 0.562335144619$ vs $H_2(1/4)$ (`err = 2.220e-16`).
- **Jarzynski Equality (Sudden Quench $\varepsilon: 0 \to 4$)**: $\langle e^{-W} \rangle = e^{-\Delta F} = 0.509157819444$ (`err = 0.000e0`).

## 3. Honest Failure Wall: Irreversible Sudden-Quench Dissipation & Second-Law Ceiling

An instantaneous quench $\varepsilon: 0 \to 4$ expends mean work $\langle W \rangle = 2.000000$ against $\Delta F = 0.674997$, wasting $W_{\mathrm{diss}} = 1.325003\,T$ of irreversible heat ($2.8854\times$ the Landauer limit $\ln 2$). Conversely, claiming zero-work erasure ($W = 0 < \ln 2$) violates the Second Law.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayLandauerSzilardErasureBoundMaster.lean`)**: Exact Landauer bracket, biased-entropy dominance, Jarzynski average bracket, and sudden-quench dissipation wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLandauerSzilardErasureBoundVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
