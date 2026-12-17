# Perron-Frobenius Primitive Mixing, Wielandt Exponent & Imprimitive Cycle Wall

## Overview

This suite formally verifies Perron-Frobenius geometric convergence of primitive Markov chains ($P^2 > 0$, SLEM $= 1/2$, mixing error $6.063 \times 10^{-13}$ by $k = 40$) and Wielandt's sharp primitive exponent bound $(n - 1)^2 + 1 = 5$ on the $3 \times 3$ Wielandt matrix ($W^4$ retains a zero, $W^5 > 0$), contrasted with the **imprimitive 3-cycle permutation wall** $C_3$ whose total-variation distance stays frozen at $2/3$ forever ($> 1.099 \times 10^{12}\times$ worse at $k = 40$).

## Mathematical Formulation

For an irreducible primitive stochastic matrix $P \ge 0$ with $P^m > 0$ ($m \le (n - 1)^2 + 1$):

$$
P = \begin{pmatrix} 1/2 & 1/2 & 0 \\ 1/2 & 0 & 1/2 \\ 0 & 1/2 & 1/2 \end{pmatrix},
\qquad
\operatorname{spec}(P) = \left\lbrace 1, \tfrac{1}{2}, -\tfrac{1}{2} \right\rbrace,
\qquad
\lVert P^k v_0 - \pi \rVert_{\mathrm{TV}} \le \left(\tfrac{1}{2}\right)^k.
$$

1. **Primitive Mixing & Sharp Wielandt Bound**: $\min_{i,j} (P^2)_{ij} = 1/4 > 0$, $\lVert P^{40} e_1 - \pi \rVert_{\mathrm{TV}} = 6.063 \times 10^{-13} < 2^{-40}$, and the $3 \times 3$ Wielandt matrix hits $(3-1)^2 + 1 = 5$ sharply ($1$ zero in $W^4$, $\min W^5 = 1$).
2. **Honest Failure Wall (Imprimitive 3-Cycle $C_3$)**: $C_3$ is irreducible with stationary distribution $\pi = (1/3, 1/3, 1/3)$, yet has peripheral eigenvalues $e^{\pm 2\pi i / 3}$ on the unit circle; $\lVert C_3^{40} e_1 - \pi \rVert_{\mathrm{TV}} = 2/3$ forever ($1.0995 \times 10^{12}\times$ larger than $P^{40}$).

## Pure-Rust (`-O`) Oracle Verification Summary

| Metric | Observed Value | Exact / Bound | Status |
| :--- | :--- | :--- | :--- |
| Primitive $\min (P^2)_{ij}$ | $0.250000000000$ | exact $1/4 > 0$ | PASS |
| TV mixing error at $k = 40$ | $6.063 \times 10^{-13}$ | $< 2^{-40} = 9.095 \times 10^{-13}$ | PASS |
| Wielandt $W^4$ zeros / $\min W^5$ | $1$ zero / $\min = 1.0$ | sharp $(n-1)^2 + 1 = 5$ | PASS |
| Wall: imprimitive $C_3$ TV at $k = 40$ | $0.666666666667$ ($2/3$) | $1.10 \times 10^{12}\times$ worse | WALL VERIFIED |

## Machine-Checked Formal Proof Coverage

- **Mathlib4 Master (`PerronFrobeniusPrimitiveMixingMathlib.lean`)**: 16 theorems (stochastic rows, stationary fixed point, Wielandt formula & derivative, spectral gap, and imprimitive cycle disproofs).
- **Standalone Zero-Mathlib (`PerronFrobeniusPrimitiveMixingStandalone.lean`)**: 18 theorems (15 core integer/scaled theorems + 3 live Holiday SOS certificates: `10x10` Perron primitive spectral, `8x8` Wielandt exponent cone, `6x6` Markov $L^2$ contraction).
- **Proof Hygiene**: `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, `OOD AUC = 1.0000`.
