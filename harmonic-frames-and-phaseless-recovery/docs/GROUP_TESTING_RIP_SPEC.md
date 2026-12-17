# Kautz–Singleton Disjunct Group Testing & Coherence-Certified Compressed Sensing (RIP)

- **Mathlib4 Suite:** `HolidayGroupTestingRipMaster.lean`
- **Standalone Zero-Mathlib Suite:** `HolidayGroupTestingRipVerified.lean`
- **Pure-Rust Numerical Oracle:** `group_testing_rip_oracle.rs`
- **Live Holiday Campaign Summary:** SOS `3/3`, Mode-2 `10` proved + `0` disproved, OOD AUC `0.2812`.

## 1. Mathematical Overview

A binary measurement matrix $M \in \lbrace 0, 1 \rbrace^{m \times N}$ is **$d$-disjunct** if no column is contained in the boolean union of any $d$ other columns, guaranteeing **zero false negatives and zero false positives** under Combinatorial Orthogonal Matching Pursuit (COMP).

Concatenating a $[q, k, q - k + 1]_q$ Reed–Solomon code over $\mathbb{F}_q$ with the identity indicator yields an explicit Kautz–Singleton matrix with $m = q^2$ tests for $N = q^k$ items, column weight $w = q$, pairwise overlap $\le k - 1$, and deterministic $d$-disjunctness whenever:

$$
d (k - 1) < q, \qquad \delta_k \le (k - 1) \mu < 1.
$$

## 2. Verified Formal & Numerical Results

- **Kautz–Singleton $\mathbb{F}_7$ ($m = 49$, $N = 343$, $d = 3$):** `200 / 200` exact support recoveries (`0` false positives, `7.0x` compression) vs random Bernoulli pooling (`174 / 200`, `30` false positives).
- **Kautz–Singleton $\mathbb{F}_{11}$ ($m = 121$, $N = 1,331$, $d = 5$):** `200 / 200 = 100%` exact support recovery at `11.0x` compression.
- **Honest Over-Capacity Wall ($d = 7 > 3$ on $\mathbb{F}_7$):** Cleanly drops to `0 / 50` exact recovery when the disjunctness threshold $d(k-1) < q$ is violated.
- **Holiday Engine Verification:** `3 / 3` live SOS certificates (`10x10`, `8x8`, `6x6`, `err = 0.0`) + zero-LLM Mathlib4 & Standalone Lean 4 proofs (`0 sorry`).
