# 1D Kitaev p-Wave Superconductor, Majorana Edge Zero Modes & Topological Phase Wall

- **Mathlib4 Suite:** `HolidayKitaevMajoranaChainMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayKitaevMajoranaChainVerified.lean`
- **Pure-Rust Numerical Oracle:** `majorana_kitaev_chain_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `1.0000`.

## 1. Mathematical Overview

The 1D Kitaev $p$-wave superconducting chain hosts a topological phase transition controlled by the $\mathbb{Z}_2$ Pfaffian sign $\nu = \operatorname{sgn}((\mu - 2t)(\mu + 2t))$. For $\lvert \mu \rvert < 2t$ ($\nu = -1$), the Bogoliubov–de Gennes (BdG) spectrum exhibits unpaired **Majorana edge zero modes** whose energy splitting is exponentially protected in chain length $L$:

$$
E(k)^2 = (2t \cos k + \mu)^2 + (2 \Delta \sin k)^2, \qquad E_0(L) \sim \left(\frac{\lvert \mu \rvert}{2t}\right)^L.
$$

## 2. Verified Formal & Numerical Results

- **Kitaev Sweet Spot ($t = \Delta = 1, \mu = 0, L = 10$):** Majorana edge mode `E_0 = 4.291e-17` (exact zero) inside an exact bulk gap `2.000000`.
- **Exponential Topological Protection ($\mu = 0.8 < 2t$):** Splitting collapses from `6.882e-3` ($L = 6$) to `2.819e-5` ($L = 12$) to `1.154e-7` ($L = 18$) — **`5.96e4x` exponential suppression**.
- **Honest Trivial Phase Wall ($\mu = 3.0 > 2t$):** Zero sub-gap modes (`E_min = 1.099128 >= |mu - 2t| = 1.0`).
