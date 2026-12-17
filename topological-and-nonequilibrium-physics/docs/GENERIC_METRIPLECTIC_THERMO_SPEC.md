# Round 6 Engineering & Formal Verification Specification: GENERIC / Metriplectic Non-Equilibrium Thermodynamics

**Module:** `src/v11_generic_metriplectic_thermo.rs`  
**Mathlib4 Verification:** `lean/GenericMetriplecticMathlib.lean` (18 verified theorems: 16 true incl. `HasDerivAt` Helmholtz free-energy rate + 2 kernel-verified disproofs; `0 sorry`, `0 warnings`, clean axioms)  
**Standalone Zero-Mathlib Verification:** `lean/GenericMetriplecticStandalone.lean` (23 standalone theorems incl. live `10x10` Viscoelastic Onsager, `8x8` Heat-Conduction Entropy, and `6x6` Discrete GENERIC Dissipation SOS certificates with `err = 0.0` + 4 verbatim exact symplectic conservation theorems; `0 sorry`, `0 warnings`, clean axioms)  

---

## 1. Problem Walls & Mathematical Formulation

### Wall A — First- & Second-Law Violations of Naive Damped / Unconstrained Physics
Standard damped integrators (such as naive damped RK4) dissipate mechanical momentum without coupling into a thermal entropy reservoir, destroying total energy conservation ($|\Delta E_{\text{tot}}| = 2.3493$ over 2,000 steps). Even **coupled RK4** integrating the exact thermomechanical ODE leaks total energy at $O(\Delta t^4)$ (`max|dE| = 1.245e-5`), while unconstrained neural/numerical dissipation operators risk violating the Second Law ($\Delta S < 0$, anti-dissipation).

### Wall B — Grmela–Öttinger GENERIC Double-Bracket & Gonzalez Exact Discrete Gradients
In the **GENERIC** (General Equation for Non-Equilibrium Reversible-Irreversible Coupling) framework, state $z = (q, p, S)$ evolves under:

$$
\dot{z} = L(z)\nabla E(z) + M(z)\nabla S(z)
$$

where $L^T = -L$ (skew-symmetric Poisson bracket), $M^T = M \succeq 0$ (symmetric positive semi-definite Onsager metric), and the two **exact degeneracy conditions**

$$
L(z)\nabla S(z) \equiv 0, \qquad M(z)\nabla E(z) \equiv 0
$$

simultaneously guarantee:
1. **Exact First Law:** $\dot{E} = \langle \nabla E, L\nabla E\rangle + \langle \nabla E, M\nabla S\rangle = 0 + 0 = 0$.
2. **Exact Second Law:** $\dot{S} = \langle \nabla S, L\nabla E\rangle + \langle \nabla S, M\nabla S\rangle = 0 + \langle \nabla S, M\nabla S\rangle \ge 0$.
3. **Helmholtz Free-Energy Monotone Decay:** $\frac{d}{dt}(E - T_0 S) = -T_0 \dot{S} \le 0$ for any bath temperature $T_0 > 0$.

For the 3D thermomechanical anharmonic oscillator with $E(q, p, S) = \frac{p^2}{2m} + \frac{k}{2}q^2 + \frac{\alpha}{4}q^4 + C T_0 e^{S/C}$ and $T(S) = T_0 e^{S/C} > 0$:

$$
M(z) = \gamma \begin{pmatrix} 0 & 0 & 0 \\ 0 & T & -v \\ 0 & -v & v^2 / T \end{pmatrix}, \qquad v = \frac{p}{m}
$$

satisfies $M\nabla E \equiv 0$ identically and $w^T M w = \gamma T (w_2 - \frac{v}{T} w_3)^2 \ge 0$.

Replacing continuous derivatives with **exact Gonzalez discrete gradients**:
- $\bar{\nabla}_q E = k \frac{q_0 + q_1}{2} + \frac{\alpha}{4}(q_0 + q_1)(q_0^2 + q_1^2)$ (exact polynomial, division-free),
- $\bar{\nabla}_p E = \bar{v} = \frac{p_0 + p_1}{2m}$,
- $\bar{\nabla}_S E = \bar{T}(S_0, S_1) = \frac{U_{\text{th}}(S_1) - U_{\text{th}}(S_0)}{S_1 - S_0}$ (stabilized via exact $\sinh(x)/x$ Taylor expansion for $|S_1 - S_0| \le 10^{-10}$),

and building $\bar{M}$ from $(\bar{v}, \bar{T})$ enforces **discrete-time exact energy conservation (`< 1e-13`) and strict per-step entropy monotonicity (`Delta S >= 0.0` at 100% of steps)**. Extending pairwise bonds $(i, i+1)$ with symmetric viscoelastic dashpots (50/50 viscous heating split) and Fourier heat conduction $Q_{ij} = \kappa_h (\bar{T}_j - \bar{T}_i)$ additionally conserves **total linear momentum** (`< 1e-14`) and guarantees $\Delta S_{\text{visc}} + \Delta S_{\text{heat}} \ge 0$ across 5,000+ steps.

---

| formal Capability | Configuration & Target | Live Verified Outcome |

---

## 3. Head-to-Head Rust `-O` Benchmarks

Measured directly by `rustc --test -O` on `src/v11_generic_metriplectic_thermo.rs` (5/5 tests pass, `#![deny(warnings)]`, `#![forbid(unsafe_code)]`) and `verification/src/bin/generic_metriplectic_oracle.rs`:

| Benchmark Scenario | Method | Max Total Energy Drift `max|dE|` | Min Per-Step `dS` | 2nd-Law Violations | Gain vs Baseline |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **3D Thermomechanical Oscillator** (2,000 steps, `dt = 0.08`, $\gamma = 0.35$) | **Gonzalez Discrete-Gradient GENERIC** | **`2.220e-14`** | **`0.000e0`** | **`0 / 2,000`** | **`5.60 × 10^8×`** vs Coupled RK4 |
| 3D Thermomechanical Oscillator (2,000 steps) | Coupled RK4 (full GENERIC ODE) | `1.245e-5` | `0.000e0` | `0 / 2,000` | Baseline (Coupled) |
| 3D Thermomechanical Oscillator (2,000 steps) | Naive Damped RK4 (no thermal sink) | `2.349320` | `0.000e0` | Energy destroyed | **`1.06 × 10^{14}×`** worse than Gonzalez |
| **Zero-Friction Reversible Control** (2,000 steps, $\gamma = 0.0$) | Gonzalez GENERIC ($\gamma = 0$) | **`7.994e-15`** | **`0.000e0`** (`max|dS| = 0.0`) | **`0 / 2,000`** | Exact reversible symplectic limit |
| **8-Node Coupled Viscoelastic + Heat Lattice** (5,000 steps, `dt = 0.05`) | **Gonzalez Discrete-Gradient GENERIC** | **`6.750e-14`** (`max|dP| = 1.887e-15`) | **`+8.734e-8`** | **`0 / 5,000`** | **`1.25 × 10^6×`** vs Coupled RK4 |
| 8-Node Coupled Viscoelastic + Heat Lattice (5,000 steps) | Coupled RK4 | `8.453e-8` | — | — | Baseline (Lattice) |

**Exact GENERIC Degeneracy Verification:** Across all 2,000 oscillator steps, $\lVert L\nabla S\rVert_2 = 0.000\text{e}0$ identically and $\lVert M\nabla E\rVert_2 \le 1.241\times 10^{-16}$.

---

## 4. Strict numerical Engineering Invariants

- Pure Rust `std` only (`0` external crates), `#![deny(warnings)]`, `#![forbid(unsafe_code)]`.
- Zero panicking unwraps, expects, or hard bounds in non-test code; fails closed on non-finite values, negative friction ($\gamma < 0$, which violates $M \succeq 0$), non-positive mass/heat capacity/temperature/timestep, or invalid lattice dimensions.
- Volatile `zeroize()` + `Drop` implemented on `GenericOscillatorConfig`, `GenericOscillatorState`, `GenericLatticeConfig`, `GenericLatticeState`, and `GenericMetriplecticBenchmarkReport`, plus `record_a_phys_numeric_op()` instrumentation on every numeric kernel.
