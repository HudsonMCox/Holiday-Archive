# Hadamard Determinant Bound (Sylvester $H_4$), Fischer SPD Block Bound & Indefinite Violation Wall

## 1. Overview & Mathematical Statement

For any real matrix $A \in \mathbb{R}^{n \times n}$, **Hadamard's determinant inequality** bounds the volume of the parallelotope spanned by its rows:

$$
\lvert \det A \rvert^2 \le \prod_{i=1}^{n} \lVert a_i \rVert_2^2,
$$

with equality if and only if rows are mutually orthogonal (saturated on $\lbrace \pm 1 \rbrace^{4 \times 4}$ by the Sylvester–Hadamard matrix $H_4$ with $\lvert \det H_4 \rvert = 16$). For any symmetric positive-definite block matrix $`M = \bigl(\begin{smallmatrix} B & C \\ C^T & D \end{smallmatrix}\bigr) \succ 0`$, **Fischer's inequality** sharpens Hadamard to

$$
\det M \le \det(B)\,\det(D).
$$

## 2. Exact Integer Verification (`hadamard_fischer_det_oracle.rs`)

- **Sylvester–Hadamard $H_4$ Saturation**: $\det H_4 = 16$, $(\det H_4)^2 = 256 = 4^4$, `slack = 0`.
- **4x4 SPD Tridiagonal Matrix**: $\det(B) = \det(D) = 15$, $\det(M) = 209 < 225 = \det(B)\det(D)$ (`Fischer gap = 16`).

## 3. Honest Failure Wall: Indefinite Symmetric Block Matrix Violates Fischer's Inequality

Dropping positive-definiteness breaks Fischer's inequality completely: for the symmetric indefinite $4 \times 4$ matrix with $B = D = \mathrm{diag}(1, -1)$ ($\det B = \det D = -1 \implies \det B\det D = +1$) and coupling $`C = \bigl(\begin{smallmatrix} 0 & 2 \\ 2 & 0 \end{smallmatrix}\bigr)`$, the exact determinant jumps to $\det(M_{\text{indef}}) = +25 \gg +1$ (`violation = +24`), even though Hadamard's bound $25^2 = 625 = 5^4$ continues to hold!

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayHadamardFischerDetBoundMaster.lean`)**: Exact $H_4$ saturation, SPD Fischer gap `16`, universal 2x2 Hadamard identity, and indefinite `+24` Fischer violation wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayHadamardFischerDetBoundVerified.lean`)**: 15 integer core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
