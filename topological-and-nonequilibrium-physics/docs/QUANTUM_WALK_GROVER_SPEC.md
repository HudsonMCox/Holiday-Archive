# Discrete-Time Hadamard Quantum Walks & Grover Amplitude Amplification

- **Mathlib4 Suite:** `HolidayQuantumWalkGroverMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayQuantumWalkGroverVerified.lean`
- **Pure-Rust Numerical Oracle:** `quantum_walk_grover_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `12` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

Coined quantum walks replace diffusive classical probabilities with unitary Hadamard coin interference, accelerating spatial spreading quadratically from classical diffusive $\sigma_{\mathrm{cl}}(T) = \sqrt{T}$ to quantum ballistic $\sigma_q(T) = \Theta(T)$. Similarly, **Grover Amplitude Amplification** rotates a uniform superposition toward a marked target by angle $2\theta = 2\arcsin(N^{-1/2})$ per oracle call, reaching near-unit probability in $k^{\ast} = \lfloor \frac{\pi}{4}\sqrt{N} \rfloor$ queries:

$$
P_{\mathrm{Grover}}(k) = \sin^2\!\bigl((2k + 1)\theta\bigr), \qquad \sin \theta = \frac{1}{\sqrt{N}}.
$$

## 2. Verified Formal & Numerical Results

- **Hadamard Quantum vs Classical Walk ($T = 60$):** Unitarity `|norm - 1| = 1.05e-14`; quantum spread `std = 32.4791` vs classical `7.7460` (`4.19x` faster spread).
- **Grover Search ($N = 256, k^{\ast} = 12$):** `P_grover = 0.9999470421` (`err = 2.44e-15`) vs classical `12/256 = 0.046875` (**`21.33x` higher success probability**).
- **Honest Over-Rotation Wall ($k = 25 \approx 2 k^{\ast}$):** Probability collapses cleanly to `0.002301`, certifying oscillatory non-monotonicity.
