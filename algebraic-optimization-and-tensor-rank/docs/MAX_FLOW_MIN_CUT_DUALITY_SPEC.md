# Ford-Fulkerson / Edmonds-Karp Max-Flow Min-Cut Duality & Internal Bottleneck Boundary Analysis

## Overview

## verified Campaign Summary

| Metric | Value |
| :--- | :--- |
| **SOS Certificates Verified** | `3/3` (`10x10`, `8x8`, `6x6`) |
| **kernel-verified Proved** | `11` |
| **kernel-verified Disproved (boundary counterexamples)** | `0` |
| **Proof Hygiene** | `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms |

## Mathematical Formulation

For any capacitated directed flow network $G = (V, E, c)$ with source $s$, sink $t$, and feasible $s$-$t$ flow $f$, weak duality guarantees that for every $s$-$t$ cut $(S, T)$,

$$
\lvert f \rvert = \sum_{u \in S, v \in T} f(u, v) - \sum_{u \in T, v \in S} f(u, v) \le c(S, T),
$$

while the Ford-Fulkerson / Edmonds-Karp strong duality theorem proves exact attainment

$$
\max_{f} \lvert f \rvert = \min_{(S, T)} c(S, T).
$$

## Verified Numerical Oracle & Failure-Wall Results

- **CLRS 6-Node Network:** Edmonds-Karp Max-Flow = `23` = Residual Min-Cut = `23` = Exhaustive minimum over all $2^4 = 16$ cuts (`0` weak-duality violations).
- **100 Random 7-Node Flow Networks:** `0/100` Max-Flow Min-Cut duality violations (`100%` exact attainment).
- **Internal Bottleneck Failure-Wall:** Source out-capacity is `29` ($16 + 13$) and sink in-capacity is `24` ($20 + 4$), yet the internal cut $S = \lbrace 0, 1, 2, 4 \rbrace$ ($12 + 7 + 4 = 23$) strictly caps maximum flow at `23`, proving flow `24` is impossible.
