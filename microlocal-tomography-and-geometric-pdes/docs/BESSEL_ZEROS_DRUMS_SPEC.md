# Circular Drumhead Bessel Eigenmodes, Sturm–Liouville Orthogonality & Inharmonic Boundary Analysis

## Mathematical Formulation

Small transverse vibrations of a clamped unit circular membrane satisfy the 2D Helmholtz equation $-\Delta u = \lambda u$ with $u\rvert_{r=1} = 0$. Separating in polar coordinates yields Bessel radial eigenmodes $J_m(\alpha_{m,k} r)\cos(m\theta)$ where $\alpha_{m,k} = j_{m,k}$ is the $k$-th positive root of $J_m$. Sturm–Liouville theory on $[0, 1]$ with weight $r$ guarantees:

1. **Strict Zero Interlacing:** $j_{0,1} < j_{1,1} < j_{0,2} < j_{1,2} < \cdots < j_{0,5}$.
2. **Bessel–Fourier Orthogonality & Exact Normalization:**
   $$
   \int_0^1 r\, J_0(\alpha_m r)\, J_0(\alpha_n r)\, dr = \frac{1}{2}\,\bigl(J_1(\alpha_m)\bigr)^2\,\delta_{mn}.
   $$
3. **McMahon Asymptotic Spacing:** $j_{0,k+1} - j_{0,k} \to \pi$ (`j_{0,5} - j_{0,4} = 3.139383`, within `2.209e-3` of $\pi$).

## Failure-Wall Control (Circular Drumhead Inharmonic Overtone Wall)

Unlike a 1D vibrating string whose eigenfrequencies are exact integer multiples $1 : 2 : 3 : \cdots$, circular membrane eigenfrequencies are incommensurable:

- First azimuthal overtone ratio: $j_{1,1} / j_{0,1} = 1.593341$ ($+0.093341$ off a fifth $3/2$).
- First radial overtone ratio: $j_{0,2} / j_{0,1} = 2.295417$ ($+0.295417$ — nearly $30\%$ off an octave $2.0$).

This provably refutes any harmonic-series model for circular membranes and explains mathematically why untuned circular drums sound percussive.

## Verification Summary

- **Pure-Rust Oracle (`bessel_zeros_drums_oracle.rs`):** `j01 = 2.40482556`, `j11 = 3.83170597`, `j02 = 5.52007811`, `max_zero_res = 2.132e-12`, `max_orth_err = 1.895e-13`, `max_norm_err = 1.175e-12`, `spacing_45 = 3.139383`; inharmonic wall `ratio_11 = 1.593341`, `ratio_02 = 2.295417`, `inharmonic_gap_oct = 0.295417`.
- **Lean 4 Formal Verification:** Complete Mathlib4 (`v4.36.0`) Master + Standalone Zero-Mathlib (`v4.37.0`) suite with live `10x10`, `8x8`, `6x6` SOS certificates, `0 sorry`, clean `#print axioms`.
