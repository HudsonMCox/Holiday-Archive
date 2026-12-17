# Green–Stokes Circulation Theorem, Conservative Path Independence & Aharonov–Bohm Boundary Analysis

## Mathematical Formulation

For a $C^1$ vector field $\mathbf{F} = (F_x, F_y)$ on a compact planar domain $\Omega$ with positively oriented piecewise-smooth boundary $\partial\Omega$, **Green's theorem** (the 2D Stokes theorem $\int_{\partial\Omega} \omega = \int_\Omega d\omega$) states

$$
\oint_{\partial\Omega} (F_x\,dx + F_y\,dy) = \iint_\Omega \left(\frac{\partial F_y}{\partial x} - \frac{\partial F_x}{\partial y}\right) dA.
$$

- On the ellipse $(x/a)^2 + (y/b)^2 \le 1$ ($a = 1.6, b = 0.9$) for $\mathbf{F}(x, y) = (x^2 y - y^3,\, x^3 + 2 x y^2)$, the curl is $2x^2 + 5y^2 \ge 0$, giving exact circulation $\frac{\pi a b}{4}(2a^2 + 5b^2) = 10.37102567$.
- For any conservative gradient field $\mathbf{G} = \nabla \phi$, mixed partials cancel ($\partial_x \partial_y \phi - \partial_y \partial_x \phi = 0$) and closed-loop circulation vanishes identically.
- On the annulus $R_{\mathrm{in}} \le r \le R_{\mathrm{out}}$, outer minus inner circulation equals the exact annular curl integral $\frac{7\pi}{4}(R_{\mathrm{out}}^4 - R_{\mathrm{in}}^4)$.

## Topological Failure-Wall Control (Aharonov–Bohm / Punctured-Plane $H^1_{\mathrm{dR}}$ Wall)

On the punctured plane $\mathbb{R}^2 \setminus \lbrace 0 \rbrace$, the vortex 1-form

$$
\omega = \frac{-y\,dx + x\,dy}{x^2 + y^2}
$$

is **closed** ($d\omega = 0$ identically everywhere away from the origin), so any contractible loop avoiding the origin has circulation $0$ (`1.110e-16`). Yet because $\mathbb{R}^2 \setminus \lbrace 0 \rbrace$ is not simply connected ($H^1_{\mathrm{dR}}(\mathbb{R}^2 \setminus \lbrace 0 \rbrace) \cong \mathbb{R}$), any loop enclosing the origin accumulates quantized circulation $\oint \omega = 2\pi = 6.28318531$ (`err = 6.217e-15`), refuting the naive claim that $\nabla \times \mathbf{F} = 0$ globally implies $\oint \mathbf{F} \cdot d\mathbf{r} = 0$.

## Verification Summary

- **Pure-Rust Oracle (`stokes_green_circulation_oracle.rs`):** `exact_stokes = 10.37102567`, `stokes_err = 1.776e-15`, `cons_circ = -3.296e-16`, `annulus_err = 6.395e-14`; Aharonov–Bohm wall `max_local_curl = 1.110e-10`, `vortex_outside = 1.110e-16`, `vortex_enclosing = 6.28318531`, `vortex_2pi_err = 6.217e-15`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
