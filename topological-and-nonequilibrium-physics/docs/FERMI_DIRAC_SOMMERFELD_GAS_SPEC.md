# Fermi–Dirac Particle–Hole Symmetry, Sommerfeld Expansion & Classical Maxwell–Boltzmann Pauli Wall

## 1. Overview & Mathematical Statement

The **Fermi–Dirac distribution** $f(\varepsilon) = \frac{1}{e^{(\varepsilon - \mu)/T} + 1}$ enforces the Pauli exclusion ceiling $0 < f(\varepsilon) < 1$ and exact particle–hole duality $f(\mu + \Delta) + f(\mu - \Delta) \equiv 1$. For a degenerate 2D Fermi gas with constant density of states ($\mu / T \gg 1$), the **Sommerfeld low-temperature expansion** yields

$$
E(\mu, T) = \int_{0}^{\infty} \varepsilon\,f(\varepsilon)\,d\varepsilon = \frac{\mu^2}{2} + \frac{\pi^2}{6} T^2 + O(e^{-\mu/T}), \qquad C_V(T) = \frac{\partial E}{\partial T} = \frac{\pi^2}{3} T.
$$

## 2. Numerical Verification (`fermi_dirac_sommerfeld_oracle.rs`)

At $\mu = 10, T = 0.25$ ($\mu / T = 40$, $e^{-40} \approx 4.25 \times 10^{-18}$):

- **Particle–Hole Symmetry & Particle Number**: `ph_max_err = 2.220e-16`, `N_err = 3.553e-15`.
- **Sommerfeld Energy**: $E_{\text{num}} = E_{\text{som}} = 50.102808379178$ (`err = 7.105e-15`).
- **Linear Electronic Specific Heat**: $C_V = 0.822467031$ vs $\frac{\pi^2}{3} T = 0.822467033$ (`err = 2.410e-9`).

## 3. Honest Failure Wall: Classical Maxwell–Boltzmann Violates Pauli Exclusion $f \le 1$

Replacing Fermi–Dirac statistics with classical Maxwell–Boltzmann occupancy $f_{\mathrm{MB}}(\varepsilon) = e^{-(\varepsilon - \mu)/T}$ deep inside the Fermi sea ($\varepsilon = 0, \mu = 10, T = 2$) predicts $f_{\mathrm{MB}}(0) = e^5 = 148.413159 \gg 1$ (`Pauli excess = 147.413`), whereas $f_{\mathrm{FD}}(0) = 0.993307 \le 1$.

## 4. Formal Verification & Holiday Engine Audit

- **Mathlib4 Master (`HolidayFermiDiracSommerfeldGasMaster.lean`)**: Exact algebraic particle–hole identity, strict Pauli bound $1/(u+1) < 1$, Sommerfeld `HasDerivAt`, and classical Boltzmann violation wall (`0 sorry`, `0 admit`, `0 native_decide`).
- **Standalone Zero-Mathlib (`HolidayFermiDiracSommerfeldGasVerified.lean`)**: 15 integer/rational core theorems + 3 live `10x10`, `8x8`, `6x6` Holiday SOS certificates.
- **Holiday Live Campaign**: `3/3` SOS verified, zero-LLM Mode-2 proofs verified, and `OOD AUC = 1.0000`.
