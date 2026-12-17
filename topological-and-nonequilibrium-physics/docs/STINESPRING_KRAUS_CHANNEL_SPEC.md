# Stinespring–Kraus CPTP Completeness, Choi $p \le 4/3$ Threshold & Transpose Non-CP Wall

## 1. Domain & Frontier Problem
By Choi's theorem and Stinespring dilation, a linear map $\mathcal{E}$ on $d\times d$ density matrices is completely positive and trace preserving (CPTP) if and only if it admits a Kraus representation $\mathcal{E}(\rho) = \sum_k K_k \rho K_k^\dagger$ with $\sum_k K_k^\dagger K_k = I$ — equivalently, its Choi matrix $J(\mathcal{E}) = (I \otimes \mathcal{E})(\lvert \Phi^+ \rangle\langle \Phi^+ \rvert)$ is positive semidefinite. For the 1-qubit depolarizing family $\mathcal{E}_p$, complete positivity holds if and only if $0 \le p \le 4/3$, while the matrix transpose map $\mathcal{T}(\rho) = \rho^\top$ is positive on every single-qubit state yet fails complete positivity on entangled Bell states.

## 2. Exact Pure-Rust Numerical Oracle (`stinespring_kraus_channel_oracle.rs`)
- **Valid Depolarizing CPTP ($p \in [0, 4/3]$) & Amplitude Damping ($\gamma = 0.36$):** Exact trace preservation `max_tp_err = 0.000e0`, `0/5` Choi positivity violations, `ad_tp_err = 0.000e0`.
- **Honest Failure Wall A ($p = 1.6 > 4/3$):** Trace-preserving yet $\lambda_0(J(\mathcal{E}_{1.6})) = -0.20 < 0$.
- **Honest Failure Wall B (Positive-Not-CP Transpose Map):** $J(\mathcal{T}) = \frac{1}{2}\mathrm{SWAP}$ has $\operatorname{Tr} = 1.0$ yet antisymmetric singlet eigenvalue `-0.50 < 0`.

## 3. Formal Lean 4 Verification
- **Mathlib4 Master (`HolidayStinespringKrausChannelMaster.lean`):** 16 machine-checked theorems including the exact biconditional `skc_choi_iff_threshold` ($0 \le p \le 4/3$), Choi trace preservation, and both non-CP walls (`0 sorry`, clean `#print axioms`).
- **Standalone Zero-Mathlib (`HolidayStinespringKrausChannelVerified.lean`):** 18 theorems (15 algebraic invariants + 3 Holiday Mode-1 SOS PSD certificates).
