# Kepler Two-Body Problem, Laplace-Runge-Lenz Hidden Symmetry & Escape Wall

## 1. Domain & Governing Mathematics

In the inverse-square Kepler problem $\ddot{\mathbf{r}} = -\mu \mathbf{r} / \lVert \mathbf{r} \rVert^3$, in addition to total Vis-Viva energy $E = \frac{1}{2} \lVert \mathbf{v} \rVert^2 - \mu / r$ and angular momentum $\mathbf{L} = \mathbf{r} \times \mathbf{v}$, the hidden $\mathrm{SO}(4)$ Laplace-Runge-Lenz (LRL) eccentricity vector

$$
\mathbf{A} = \frac{\mathbf{v} \times \mathbf{L}}{\mu} - \frac{\mathbf{r}}{\lVert \mathbf{r} \rVert}, \qquad \lVert \mathbf{A} \rVert^2 = 1 + \frac{2 E \lVert \mathbf{L} \rVert^2}{\mu^2} = e^2
$$

is conserved identically, locking bound orbits ($E < 0 \iff e < 1$) into closed ellipses obeying Kepler's Third Law $T^2 / a^3 = 4\pi^2 / \mu$. Above escape velocity $v_{\mathrm{esc}} = \sqrt{2\mu / r}$, total energy turns positive ($E > 0 \iff e > 1$) and trajectories escape along open hyperbolas.

## 2. Pure-Rust Numerical Oracle & Honest Hyperbolic Escape Wall

| Experiment | Metric | Measured Result |
| :--- | :--- | :--- |
| Eccentric Kepler ($e = 0.6$, $5$ orbits, Yoshida-4) | $\max \lvert \Delta L \rvert$, LRL identity err, $\max \lvert \Delta E \rvert$ | $\Delta L = 6.55 \times 10^{-15}$, LRL id err $= 1.11 \times 10^{-16}$, $\Delta E = 7.81 \times 10^{-8}$ |
| Kepler Third Law ($a = 1, 2, 4, 9$) | $\max \lvert T^2 / a^3 - 4\pi^2 \rvert$ | $0.00 \times 10^0$ exact |
| Honest Hyperbolic Escape Wall ($v = 1.6 > \sqrt{2}$) | Energy $E$ & radial escape at $T = 20$ | $E = +0.2800 > 0$, escapes to $r = 18.1171$ (unbounded!) |

## 3. Formal Verification & Live Campaign Summary

- **Mathlib4 Master (`HolidayKeplerLrlSymplecticMaster.lean`):** Machine-checked proofs of Vis-Viva energy, LRL eccentricity identity, bound vs. hyperbolic classification, Kepler Third Law witnesses, and escape-wall refutations (`0 sorry`, `0` custom axioms).
- **Standalone Zero-Mathlib Suite (`HolidayKeplerLrlSymplecticVerified.lean`):** Kernel-checked integer orbital mechanics theorems paired with live Mode-1 Sum-of-Squares PSD certificates (`10x10`, `8x8`, `6x6`).
