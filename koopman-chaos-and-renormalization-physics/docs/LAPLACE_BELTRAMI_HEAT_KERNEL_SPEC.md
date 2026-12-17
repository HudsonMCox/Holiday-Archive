# 2D Torus Heat-Kernel Trace, Weyl Short-Time Asymptotics & Long-Time Zero-Mode Topological Floor Wall

## 1. Overview & Mathematical Statement

On the flat 2-torus $\mathbb{T}^2 = [0, 2\pi)^2$ ($\mathrm{Area} = 4\pi^2$) with Laplace–Beltrami spectrum $\lambda_{m,n} = m^2 + n^2$, the **heat-kernel trace** obeys exact Poisson–Jacobi modular duality and the **Minakshisundaram–Pleijel short-time expansion**:

$$
\Theta_{\mathbb{T}^2}(t) = \sum_{m, n \in \mathbb{Z}} e^{-(m^2 + n^2)t} = \frac{\pi}{t}\,\Theta_{\mathbb{T}^2}\left(\frac{\pi^2}{t}\right) \sim \frac{\mathrm{Area}(\mathbb{T}^2)}{4\pi t} = \frac{\pi}{t} \qquad (t \to 0^+),
$$

while the spectral counting function obeys **Weyl's law** $N(\Lambda) = \#\lbrace (m, n) : m^2 + n^2 \le \Lambda \rbrace \sim \pi \Lambda$.

## 2. Numerical Verification (`heat_kernel_weyl_asymptotics_oracle.rs`)

- **Short-Time Area Recovery ($t = 0.1, 0.05$)**: $\lvert 4\pi t\,\Theta(t) - 4\pi^2 \rvert = 7.105 \times 10^{-15}$.
- **Modular Duality ($t = 1$)**: $\lvert \Theta(1) - \pi\,\Theta(\pi^2) \rvert = 4.441 \times 10^{-16}$.
- **Weyl Counting**: $N(100) = 317$, $N(1000) = 3149$, $N(10000) = 31417$ (`rel_err = 0.0034%`).

## 3. Honest Failure Wall: Long-Time $t = 10$ Zero-Mode Topological Floor Breaks Short-Time Weyl

At large diffusion time $t = 10$, the short-time Weyl formula predicts $\frac{\mathrm{Area}}{4\pi t} = \frac{\pi}{10} = 0.314159 < 1$, catastrophically underestimating the true trace $\Theta_{\mathbb{T}^2}(10) = 1.000182 \ge b_0(\mathbb{T}^2) = 1$ by **68.59%** because the harmonic zero mode $\lambda_{0,0} = 0$ imposes an unbreakable topological floor $\Theta(t) \ge b_0 = 1$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayLaplaceBeltramiHeatKernelMaster.lean`)**: Exact eigenvalue nonnegativity, Weyl counting monotonicity, modular duality error bound, and long-time topological floor wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayLaplaceBeltramiHeatKernelVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
