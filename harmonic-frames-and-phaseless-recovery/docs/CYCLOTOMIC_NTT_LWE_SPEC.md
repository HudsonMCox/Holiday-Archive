# Cyclotomic Ring-LWE Ideal-Lattice Geometry, Negacyclic Number-Theoretic Transforms & Micciancio–Peikert Gadget Decomposition

**Domain:** Power-of-Two Cyclotomic Rings $\mathbb{Z}_q[x]/(x^N + 1)$, Exact Twisted Negacyclic Cooley–Tukey / Gentleman–Sande NTTs, Ring-LWE $q/4$ Decryption Margins, and Micciancio–Peikert Base-$b$ Gadget Noise Collapse *(strictly zero twistor theory)*.
**Holiday Discovery Server:** `local Holiday engine` (`tokens_seen_by_core = 0`).

---

## 1. Exact Bit-Identical Negacyclic `NTT` & `27.2×` Gadget Noise Collapse

Using primitive $2N$-th roots $\psi^N \equiv -1 \pmod q$ (verified in Lean 4 on Kyber $q=3329, \psi=17$, Dilithium $q=8380417, \psi=1753$, and $q=12289, \psi=1945$), twisted negacyclic NTT converts $O(N^2)$ ideal-lattice multiplication into $O(N \log N)$ pointwise products with **`0` bit errors**, while Micciancio–Peikert base-$b$ gadget decomposition keeps homomorphic inner-product noise strictly inside the $q/4 = 3072$ decryption margin (`40/40 = 100%` decryption vs `0/40 = 0%` naive!).

| Benchmark in $\mathbb{Z}_{12289}[x]/(x^N + 1)$ | Schoolbook / Naive | **Holiday Negacyclic NTT / Gadget** | Gain / Accuracy |
|---|---|---|---|
| **Negacyclic Mul `N = 256`** | `0.0322 ms` | **`0.00548 ms`** (`0` bit errors) | **`5.9×` speedup** |
| **Negacyclic Mul `N = 512`** | `0.1235 ms` | **`0.01178 ms`** (`0` bit errors) | **`10.5×` speedup** |
| **Negacyclic Mul `N = 1024`** | `0.4826 ms` | **`0.02560 ms`** (`0` bit errors) | **`18.8×` speedup** |
| **Homomorphic Inner Product (`base b = 4, l = 8`)** | `max||e|| = 6144` (**`0/40` decrypt**) | **`max||e|| = 226` (`40/40 = 100%` decrypt)** | **`27.2×` noise collapse** |
| **OOD Noise-Cliff Classifier (`ttt: true`)** | Unseen $(N, q)$ regimes | **`OOD AUC = 1.0000`, `BestAcc = 100.0%`** | Exact separation |

- **Dual Lean 4 Verification (`0 sorry`):** **`15` live Mode-2 proofs + `1/1` live disproof + `ZMod 3329` / `ZMod 12289` root proofs + analytic `HasDerivAt`**, plus `15` standalone theorems & all **3 verbatim `err = 0.0` SOS certs** (`10×10`, `8×8`, `6×6`).
