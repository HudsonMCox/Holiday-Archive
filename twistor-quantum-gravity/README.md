# Twistor Quantum Gravity — Formal Lean 4 & Numerical Verification Suite

Machine-checked **Lean 4** formalizations (`0 sorry`, `0 admit`, `0 native_decide`, zero custom axioms, clean `#print axioms`) and zero-dependency **Pure-Rust (`-O`)** numerical verifiers covering the four foundational pillars of Twistor Quantum Gravity:

1. **Pillar 1 — UV Completion, Loop Finiteness & Asymptotic Safety** ([`UVCompletionAsymptoticSafety.lean`](lean/TwistorQuantumGravity/UVCompletionAsymptoticSafety.lean)) — **VERIFIED & UPLOADED**
2. **Pillar 2 — Quantum Superposition of Geometries & Indefinite Causal Order** *(uploading upon kernel verification)*
3. **Pillar 3 — Black-Hole Microstates, Unitary Page Curve & Interior Bounce** *(uploading upon kernel verification)*
4. **Pillar 4 — Falsifiable Phenomenology & Empirical Constraint Survival** *(uploading upon kernel verification)*

---

## Pillar 1 Highlights (`UVCompletionAsymptoticSafety.lean` — 31 Theorems, `0 sorry`)

- **Ghost-Free Entire-Function Twistor Propagator & $Lw_{1+\infty}$ Ward Cancellation:**
  - Proves the Stelle partial-fraction Ostrogradsky spin-2 ghost obstruction (`r_gh = -1 < 0`) vs. even entire-function `Ein(z²)` form factors (`w(-z) = w(z) ≥ 0`) preserving exact IR Einstein residue (`e^{-H(0)} = 1`) and Tomboulis–Modesto multi-loop super-renormalizability across both `L ≥ 2, a ≥ 3` and `L ≥ 3, a ≥ 2`.
  - Proves exact algebraic $Lw_{1+\infty}$ chiral Ward cancellation of the 2-loop Goroff–Sagnotti $C^3$ counterterm (`c_3* = 0`), with Pure-Rust `-O` 2-loop tail collapsing to `5.56e-96`, `1.000000` pole (ghost residue `0.0`), and timelike decay `3.95e-9` at `z = -25`.
- **Wetterich FRG Reuter–Twistor Fixed Point:**
  - Proves exact `η_N = -2` at any non-Gaussian fixed point, Litim `d = 4` `B₁(0) < 0` sign law, Routh–Hurwitz UV-attractive spiral stability (`θ_{1,2} = 1.475 ± 3.043i`), Goroff–Sagnotti UV irrelevance (`θ_{C³} = -22.98 < 0`), continuous & finite-step Cayley symplectic RG conservation, and `6×6` Lyapunov SOS coercivity.
- **Arbitrary `N`-Channel EFThedron Positivity, Constructive Ghost Detection & Resurgence:**
  - Proves **arbitrary `N`-channel** EFThedron Hankel PSD (`efthedron_general_N_channel_hankel_psd`), **arbitrary `N`-channel constructive Lagrange-annihilator fail-closed ghost detection** (`efthedron_general_N_channel_lagrange_ghost_witness`, rejecting `10/10` hostile ghost/acausal models in Rust), exact 2×2 Cauchy–Schwarz & 3×3 Vandermonde-squared Hankel determinants, `[12,6,3]` channel code `d_min = 3` via kernel `decide`, and Conformal Borel–Padé `[2/2]` resurgence.

### Reproducing Verification

```bash
cd twistor-quantum-gravity
./verify.sh
```
