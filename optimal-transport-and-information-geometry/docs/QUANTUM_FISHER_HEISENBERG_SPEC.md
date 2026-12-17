# Quantum Fisher Information, Heisenberg 1/N Metrology & Pancharatnam–Berry Phase

- **Mathlib4 Suite:** `HolidayQuantumFisherHeisenbergMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayQuantumFisherHeisenbergVerified.lean`
- **Pure-Rust Numerical Oracle:** `pancharatnam_bloch_qfi_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `9` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The Quantum Cramér–Rao Bound limits phase-estimation variance by $(\Delta \phi)^2 \ge 1 / F_Q$. Unentangled $N$-qubit product states obey the Standard Quantum Limit ($F_Q = N$), whereas maximally entangled $N$-qubit GHZ states saturate the **Heisenberg Limit** ($F_Q = N^2$). Closed geodesic loops on the Bloch sphere acquire the **Pancharatnam–Berry geometric phase** $\gamma = \Omega / 2$:

$$
F_Q(\mathrm{GHZ}_N) = N^2 = N \cdot F_Q(\mathrm{SQL}_N), \qquad \gamma_{\mathrm{Berry}} = \arg\langle \psi_1 \mid \psi_2 \rangle \langle \psi_2 \mid \psi_3 \rangle \langle \psi_3 \mid \psi_1 \rangle = \frac{\Omega}{2}.
$$

## 2. Verified Formal & Numerical Results

- **Quantum Metrology ($N = 16$ qubits):** SQL QFI `16.000000` vs GHZ Heisenberg QFI `256.000000` (`err = 1.31e-8`, **`16.00x` Fisher variance gain**).
- **Pancharatnam–Berry Octant Phase ($\Omega = \pi / 2$):** $\arg(\langle 0 \vert + \rangle \langle + \vert +i \rangle \langle +i \vert 0 \rangle) = \pi / 4$ (`err = 0.00e0`).
- **Honest Dephasing Wall ($\eta = 0.85, N = 16$):** Noisy GHZ QFI collapses to `1.4114`, **`8.19x` worse** than noisy SQL (`11.5600`).
