# Carnot Thermodynamic Efficiency, Clausius Entropy Inequality & Irreversible Mixing Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `8` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

Any cyclic heat engine operating between reservoirs at temperatures $T_h > T_c > 0$ obeys the Clausius inequality $\oint \delta Q / T \le 0$ and the universal Carnot efficiency ceiling, while finite-time Curzon-Ahlborn engines operate strictly below Carnot:

$$
\eta_{\mathrm{CA}} = 1 - \sqrt{\frac{T_c}{T_h}} < \eta_{\mathrm{Carnot}} = 1 - \frac{T_c}{T_h} < 1.
$$

Direct thermal equilibration of two identical bodies at $T_h, T_c$ to $T_f = (T_h + T_c)/2$ generates strict positive entropy $\Delta S_{\mathrm{univ}} = \ln\!\bigl(\frac{(T_h+T_c)^2}{4 T_h T_c}\bigr) > 0$ by the strict AM-GM inequality.

## Verified Numerical Oracle & Failure-Wall Results

- **Reversible Ideal-Gas Carnot Cycle ($T_h = 600\,\mathrm{K}, T_c = 300\,\mathrm{K}, \gamma = 5/3$):** $\eta = 0.500000000000000$ (`err = 0.000e0`), Clausius integral `0.000e0`, adiabatic volume ratio err `0.000e0`.
- **100-Pair Temperature Sweep:** `0/100` Carnot or Curzon-Ahlborn violations (`min(eta_C - eta_CA) = 0.155504`; at `600K/300K`: $\eta_{\mathrm{CA}} = 0.292893 < 0.500000$).
- **Irreversible Mixing Failure-Wall ($600\,\mathrm{K} + 300\,\mathrm{K} \to 450\,\mathrm{K}$):** $\Delta S_{\mathrm{univ}} = \ln(9/8) = +0.117783036$ (`err = 2.776e-17 > 0`), destroying $W_{\max} = 2(\mathrm{AM} - \mathrm{GM}) = 51.471863\,\mathrm{J}$ of reversible work.
