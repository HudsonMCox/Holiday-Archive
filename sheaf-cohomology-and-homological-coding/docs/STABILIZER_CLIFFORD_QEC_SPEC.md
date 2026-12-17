# Gottesman–Knill Clifford Stabilizer Algebra & Exact Quantum Error Correction

- **Mathlib4 Suite:** `HolidayStabilizerCliffordQecMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayStabilizerCliffordQecVerified.lean`
- **Pure-Rust Numerical Oracle:** `stabilizer_clifford_qec_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `11` proved + `2` disproved, OOD AUC `0.1406`.

## 1. Mathematical Overview

The Pauli group modulo phase on $n$ qubits is faithfully represented by the binary symplectic vector space $\mathbb{F}_2^{2n}$ equipped with the symplectic inner product

$$
\omega((x_1, z_1), (x_2, z_2)) = x_1 \cdot z_2 + z_1 \cdot x_2 \pmod 2.
$$

Clifford gates ($H, S, \mathrm{CNOT}$) act as symplectic automorphisms in $Sp(2n, \mathbb{F}_2)$, enabling exact $O(n^2)$ Gottesman–Knill stabilizer simulation versus $O(2^n)$ statevector evolution. Non-degenerate $[[n, k, 3]]$ quantum error-correcting codes must satisfy both the Quantum Hamming bound and the Quantum Singleton bound:

$$
1 + 3n \le 2^{n - k}, \qquad n - k \ge 2(d - 1).
$$

## 2. Verified Formal & Numerical Results

- **Exact `[[5, 1, 3]]` Laflamme Perfect Code:** Saturates the Quantum Hamming bound with equality ($1 + 3 \cdot 5 = 16 = 2^4$) and produces `15 / 15` distinct non-zero single-qubit Pauli syndromes.
- **Exact `[[7, 1, 3]]` Steane CSS Code:** Produces `21 / 21` unique single-qubit Pauli syndromes with independent $X$-type and $Z$-type check submatrices.
- **Gottesman–Knill $O(n^2)$ vs $O(2^n)$ Scaling:** `388.6x` faster than full statevector simulation at $n = 16$, and `29.21 us` at $n = 64$ with `0` symplectic form violations.
- **Honest $n = 4$ Quantum Hamming Wall:** Formally proves $1 + 3 \cdot 4 = 13 > 8 = 2^{4-1}$, certifying that no non-degenerate `[[4, 1, 3]]` code exists.
- **Holiday Engine Verification:** `3 / 3` live SOS certificates (`10x10`, `8x8`, `6x6`, `err = 0.0`) + zero-LLM Mathlib4 & Standalone Lean 4 proofs (`0 sorry`).
