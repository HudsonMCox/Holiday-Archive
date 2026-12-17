# Hellmann–Feynman Force Theorem, Quantum Virial Theorem & Pulay-Force Error Wall

## 1. Domain & Frontier Problem
For any smoothly parameterized Hermitian Hamiltonian $H(\lambda)$ with normalized eigenstate $H(\lambda)\lvert \psi_n(\lambda) \rangle = E_n(\lambda)\lvert \psi_n(\lambda) \rangle$, the Hellmann–Feynman theorem eliminates wavefunction derivatives from energy gradients:

$$
\frac{\partial E_n(\lambda)}{\partial \lambda} = \left\langle \psi_n(\lambda) \middle\vert \frac{\partial H}{\partial \lambda} \middle\vert \psi_n(\lambda) \right\rangle,
$$

while the quantum Virial theorem enforces exact equipartition $2\langle T \rangle = \nu \langle V \rangle$ for degree-$\nu$ homogeneous potentials ($\langle T \rangle = \langle V \rangle = E_n / 2$ for the harmonic oscillator $\nu = 2$). For any non-eigenstate variational trial state $\lvert \phi(\lambda) \rangle$, the omitted Pulay term $2\operatorname{Re}\langle \partial_\lambda \phi \vert H \vert \phi \rangle$ does not vanish and introduces large force errors.

## 2. Exact Pure-Rust Numerical Oracle (`hellmann_feynman_virial_oracle.rs`)
- **Hellmann–Feynman on $`H(\lambda) = \begin{pmatrix} 1 + \lambda & 1 \\ 1 & 3 - \lambda \end{pmatrix}`$ ($\lambda \in \lbrace -1, 0, 0.5, 1, 2 \rbrace$):** Exact analytical gradient matches $\langle \psi_0 \vert \sigma_z \vert \psi_0 \rangle$ to `exact_err = 2.220e-16` and central finite differences to `fd_err = 2.004e-10`.
- **Quantum Virial Theorem ($16$ Fock States, $\nu = 2$):** $\langle T \rangle_n = \langle V \rangle_n = E_n / 2$ holds across all $16$ eigenstates to `max_err = 1.776e-15`.
- **Honest Failure Wall (Non-Eigenstate Pulay-Force Wall at $\lambda = 0.5$):** For variational trial state $\phi(\lambda) = (\cos(\lambda/2), -\sin(\lambda/2))$, true $dE_{\mathrm{trial}}/d\lambda = 0.239713$ vs. naive $\langle \phi \vert \partial_\lambda H \vert \phi \rangle = 0.877583$ — a massive Pulay force error of `0.637870` (`> 0.63`).

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayHellmannFeynmanVirialMaster.lean`):** 16 machine-checked theorems covering avoided-crossing invariants, general homogeneous Virial relation $2(T+V) = (\nu+2)V$, eigenstate Pulay cancellation, and the non-eigenstate Pulay wall (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayHellmannFeynmanVirialVerified.lean`):** 18+ theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
