# HOMOLOGICAL_LDPC_ECC_SPEC.md

## 1. Overview & Mathematical Domain

**Module:** `numerical/src/v11_homological_ldpc_ecc.rs`
**Domain:** Homological & Hypergraph-Product LDPC Codes, Chain-Complex Tensor Products ($\partial_X \partial_Z^T = 0$), Sipser–Spielman Expander Decoding & $H^2$ Meta-Check Single-Shot Noisy-Syndrome Healing for numerical VRAM & NVMe Swap ECC (**Strictly Zero Twistor Theory**).

---

## 2. Breaking Walls A & B: Core Mathematical Inventions

### 2.1 Wall A — Exact $\mathbb{F}_2$ Hypergraph-Product Chain Complex & $PG(2,4)$-Lifted $H^2$ Meta-Check Single-Shot Healing
1. **Tillich–Zémor Hypergraph-Product CSS Complex (`HypergraphProductCss`)**:
   Given sparse binary check matrices $H_1 \in \mathbb{F}_2^{r_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{r_2 \times n_2}$:

   $$
   H_X = \begin{bmatrix} H_1 \otimes I_{n_2} & \mid & I_{r_1} \otimes H_2^T \end{bmatrix}, \qquad H_Z = \begin{bmatrix} I_{n_1} \otimes H_2 & \mid & H_1^T \otimes I_{r_2} \end{bmatrix}.
   $$

   - Exact chain-complex orthogonality: $H_X H_Z^T = (H_1 \otimes H_2^T) + (H_1 \otimes H_2^T) = 0 \pmod 2$.
   - Exact Künneth homology dimension: $k = \dim H_1(C_\bullet) = k_1 k_2 + k_1^T k_2^T$.
   - Instantiated with the **Singer Projective Plane $PG(2,4)$ incidence matrix** ($D = \lbrace 0, 1, 4, 14, 16\rbrace \pmod{21}$: $21 \times 21$, $d_v = d_c = 5$, **0 4-cycles**, $\operatorname{rank}_{\mathbb{F}_2} = 10$, $k_1 = 11$, $d = 6$, optimal Gram $H_{21}^T H_{21} = 4 I_{21} + J_{21}$ with spectral gap $25 - 4 = 21$):

     $$
     PG(2,4) \times PG(2,4) \implies N = 882,\; m_X = m_Z = 441,\; k = 242\text{ (exact Künneth match)},\; \max w_{\text{row}} = 10.
     $$

2. **$PG(2,4)$-Lifted $H^2$ Meta-Check Single-Shot Chain Complex (`HomologicalSingleShotEcc`)**:
   Let $H_0 \in \mathbb{F}_2^{11 B \times N}$ be a zero-4-cycle $(d_v = 5)$ PEG expander data check matrix and $G_{21} \in \mathbb{F}_2^{21 \times 11}$ be the systematic generator matrix of $PG(2,4)$ ($H_{21} G_{21} = 0 \pmod 2$). Define the 3-term homological complex $C_0 \xrightarrow{H_{\text{ss}}} C_1 \xrightarrow{M_{\text{ss}}} C_2$:

   $$
   H_{\text{ss}} = (I_B \otimes G_{21}) H_0, \qquad M_{\text{ss}} = I_B \otimes H_{21}, \qquad M_{\text{ss}} H_{\text{ss}} = (I_B \otimes H_{21} G_{21}) H_0 \equiv 0 \pmod 2.
   $$

   - Under simultaneous data bit-flips $e$ AND syndrome measurement corruption $\eta$, $s_{\text{noisy}} = H_{\text{ss}} e \oplus \eta$, the $H^2$ meta-syndrome isolates measurement noise exactly:

     $$
     \mu = M_{\text{ss}} s_{\text{noisy}} = M_{\text{ss}} \eta \pmod 2.
     $$

   - **Deterministic Weight-1/2 Single-Shot Theorem on $PG(2,4)$**: Because $PG(2,4)$ has $d_v = 5$ and zero 4-cycles (any two bits share at most 1 meta-check), every corrupted syndrome bit in a weight-$\le 2$ block error has $\ge 4$ unsatisfied meta-checks (`gain = 2*4 - 5 = +3 > 0`), whereas every clean syndrome bit has $\le 2$ unsatisfied meta-checks (`gain <= -1 < 0`). Exhaustively verified on all $\binom{21}{1} + \binom{21}{2} = 231/231$ patterns (`100.00%` exact healing in $\le 2$ flips, zero re-reads.).

### 2.2 Wall B — Sipser–Spielman Expander Decoding & Sharp $\gamma = 3/4$ Trapping-Set Cusp
For a $(d_v, d_c)$-regular Tanner graph where every error support $|S| \le \alpha N$ satisfies $|\Gamma(S)| > \gamma d_v |S|$ with $\gamma > \tfrac{3}{4}$:
- Double-counting edges gives $|U(S)| > (2\gamma - 1) d_v |S| > \tfrac{1}{2} d_v |S|$, guaranteeing a variable $v \in S$ with $u_v > d_v / 2$ unsatisfied checks.
- Flipping $v$ strictly reduces syndrome weight: $w_{\text{new}} = w_{\text{old}} + d_v - 2 u_v < w_{\text{old}}$, terminating in $O(N)$ linear time with **zero trapping-set stalls**.

---

## 3. Autonomous Discovery Summary 

---

## 4. Formal Verification Inventory (Zero `sorry`, Zero `admit`, Zero `native_decide`, Zero Warnings)

1. **`lean/HomologicalLdpcMathlib.lean`** (`lake env lean`, `rc = 0`, `0` warnings):
   - **18 Mathlib4 theorems** (14 formal live-verified true theorems + 2 direct corollaries + 2 formal live kernel-verified disproofs), strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
2. **`lean/HomologicalLdpcStandalone.lean`** (standalone `lean` v4.37.0, `rc = 0`, `0` warnings):
   - **22 Zero-Mathlib theorems**: 18 core theorems (incl. 2 formal disproofs) + **4 verified Mode 1 SOS certificates**:
     - `sos_petersen_tanner_expander_10x10` (`10×10`, `2*I_10 + A_Pet >= 0`, `scale_m = 60`, `6` SOS terms, `err = 0.0`)
     - `sos_pg24_singer_expander_minor_10x10` (`10×10`, `I_10 + J_10 > 0`, `scale_m = 2520`, `10` SOS terms, `err = 0.0`)
     - `sos_hgp_product_check_laplacian_8x8` (`8×8`, `H_X^T H_X + H_Z^T H_Z >= 0`, `scale_m = 30`, `6` SOS terms, `err = 0.0`)
     - `sos_fano_single_shot_syndrome_6x6` (`6×6`, `2*I_6 + J_6 > 0`, `scale_m = 210`, `6` SOS terms, `err = 0.0`)

---

## 5. Head-to-Head Pure-Rust (`rustc --edition 2021 --test -O -D warnings`) Benchmarks

1. **Exact `PG(2,4) × PG(2,4)` Hypergraph-Product CSS & Exhaustive Single-Shot Proof**:
   - `N = 882`, `k = 242` (exact Künneth match `242`), `H_X * H_Z^T == 0 (nz = 0)`, `max_row_weight = 10`.
   - Exhaustive `PG(2,4)` weight-1 & weight-2 single-shot correction: **`231 / 231` (`100.0%`)**, strictly monotone descent.
2. **Wall B — Sipser–Spielman Zero-4-Cycle Expander vs Trapping-Set Naive LDPC (`N = 180, m = 90, dv = 5`, 60 trials each)**:
   - `Err = 4`: **Expander (`0` 4-cycles) = `100.0%`** (`8.6 us/blk`, `monotone = 60/60`) vs **Trapping-Set Naive (`4,860` 4-cycles) = `0.0%`** (`6.0 us/blk`).
   - `Err = 5`: **Expander (`0` 4-cycles) = `98.3%`** (`9.2 us/blk`, `monotone = 60/60`) vs **Trapping-Set Naive (`4,860` 4-cycles) = `0.0%`** (`3.6 us/blk`).
3. **Wall A — Simultaneous Data + Corrupted-Syndrome Decoding (`N = 176`, 5 data flips + 16 corrupted syndrome bits = `9.5%` syndrome noise, 60 trials)**:
   - Uncoded: `300` residual bit errors.
   - Unhealed LDPC: **`25.0%`** block success (`252` residual bit errors).
   - **formal $PG(2,4)$-Lifted $H^2$ Meta-Check Single-Shot ECC**: **`100.0%` block success (`ExactSynHeal = 100.0%`, `0` residual bit errors, `27.7 us/blk`) — `>252×` (`∞`) BER suppression vs Unhealed & `>300×` vs Uncoded with ZERO re-reads!**
4. **Zero-Error Identity Negative Control (`N = 88`)**:
   - `meta_syndrome_weight = 0`, `syndrome_bits_flipped = 0`, `data_bits_flipped = 0`, `passed = true`.

---

## 6. numerical Safety & Security Invariants

- `#![forbid(unsafe_code)]`, `#![deny(warnings)]`-ready, pure Rust `std` (`0` external crates).
- Zero panicking unwraps, expects, or clamps in all non-test production code; fail-closed on non-binary inputs (`> 1`), duplicate/out-of-bounds matrix indices, or chain-orthogonality violations (`H_X H_Z^T != 0` or `M_ss H_ss != 0`).
- Volatile `zeroize()` + `Drop` implemented on every stateful, matrix, complex, and report struct (`SparseGF2Matrix`, `HypergraphProductCss`, `SipserSpielmanReport`, `HomologicalSingleShotEcc`, `SingleShotDecodeReport`, `ZeroErrorControlReport`).
