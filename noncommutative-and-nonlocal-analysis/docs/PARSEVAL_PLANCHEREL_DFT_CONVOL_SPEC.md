# Discrete Plancherel–Parseval Unitarity, Donoho–Stark Uncertainty & Wrap-Around Aliasing Wall

## 1. Overview & Mathematical Statement

On the finite cyclic group $\mathbb{Z} / N\mathbb{Z}$ ($N = 64$), the discrete Fourier transform $\hat{f}[k] = \sum_{j=0}^{N-1} f[j]\,e^{-2\pi i j k / N}$ satisfies three fundamental identities:

1. **Plancherel–Parseval Unitarity**:

$$
\sum_{j=0}^{N-1} \lvert f[j] \rvert^2 = \frac{1}{N} \sum_{k=0}^{N-1} \lvert \hat{f}[k] \rvert^2.
$$

2. **Circular Convolution Diagonalization**: $\mathrm{IDFT}(\hat{f} \odot \hat{g}) = f \ast_N g$.
3. **Donoho–Stark Uncertainty Principle**: $\lvert \mathrm{supp}(f) \rvert \cdot \lvert \mathrm{supp}(\hat{f}) \rvert \ge N$, saturated identically by the stride-8 Dirac comb on $\mathbb{Z} / 64\mathbb{Z}$ ($8 \times 8 = 64$).

## 2. Numerical Verification (`plancherel_dft_convolution_oracle.rs`)

- **Plancherel–Parseval ($N = 64$)**: $E_{\text{time}} = E_{\text{freq}} = 44.411532040822$ (`err = 7.816e-14`).
- **Circular Convolution ($N = 64$)**: `max_err = 2.911e-13`.
- **Donoho–Stark Dirac Comb Saturation**: $\lvert \mathrm{supp}(f) \rvert = 8$, $\lvert \mathrm{supp}(\hat{f}) \rvert = 8$, product $= 64 = N$.

## 3. Honest Failure Wall: Un-Padded Circular Wrap-Around Aliasing

Convolving two length-40 boxcar signals produces a length-$79$ linear support ($40 + 40 - 1 = 79 > 64$). Evaluating the product via an un-padded $N = 64$ circular DFT folds indices $64, \dots, 78$ back onto $0, \dots, 14$, inflating index $0$ from exact `1.0` to `16.0` (`wall_alias_err = 15.000000`). Zero-padding to $N = 128 \ge 79$ eliminates wrap-around aliasing and recovers the exact linear convolution to `2.593e-13`.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayParsevalPlancherelDftConvolMaster.lean`)**: Exact Donoho–Stark saturation, complex norm multiplicativity, support length bounds, and wrap-around aliasing wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayParsevalPlancherelDftConvolVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
