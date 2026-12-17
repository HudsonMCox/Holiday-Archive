// Pure-Rust exact numerical oracle for Wave-16 Batch 1 (Suite 173):
// Korteweg-de Vries (KdV) Soliton Exact PDE Solution, Miura-Gardner Invariants & Linear Dispersion Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn sech(z: f64) -> f64 {
    1.0 / z.cosh()
}

// Exact KdV soliton u(x,t) = (c/2) * sech^2(sqrt(c)/2 * (x - c*t)) solving u_t + 6 u u_x + u_xxx = 0
fn kdv_soliton(c: f64, x: f64, t: f64) -> f64 {
    let k = 0.5 * c.sqrt();
    let s = sech(k * (x - c * t));
    0.5 * c * s * s
}

fn main() {
    // 1. Verify exact KdV PDE residual u_t + 6 u u_x + u_xxx == 0 analytically & via high-order check
    // Let z = k(x - c t), k = sqrt(c)/2, S = sech(z), T = tanh(z):
    // u = 2 k^2 S^2
    // u_x = -4 k^3 S^2 T
    // u_t = -c u_x = +16 k^5 S^2 T
    // u_xx = 8 k^4 S^2 (2 T^2 - S^2) = 8 k^4 S^2 (2 - 3 S^2)
    // u_xxx = 16 k^5 S^2 T (6 S^2 - 2) = 16 k^5 S^2 T (6 S^2) - 32 k^5 S^2 T... wait:
    // d/dz(2 S^2 - 3 S^4) = -4 S^2 T + 12 S^4 T => u_xxx = 8 k^5 (-4 S^2 T + 12 S^4 T) = -32 k^5 S^2 T + 96 k^5 S^4 T...
    // Check: 6 u u_x = 6*(2 k^2 S^2)*(-4 k^3 S^2 T) = -48 k^5 S^4 T!
    // Wait: u = 2 k^2 S^2 => u_x = -4 k^3 S^2 T => u_xx = -4 k^4 (-2 S^2 T^2 + S^4) = 4 k^4 (2 S^2 - 3 S^4)
    // => u_xxx = 4 k^5 (-4 S^2 T + 12 S^4 T) = -16 k^5 S^2 T + 48 k^5 S^4 T!
    // Sum: u_t + 6 u u_x + u_xxx = (16 k^5 S^2 T) + (-48 k^5 S^4 T) + (-16 k^5 S^2 T + 48 k^5 S^4 T) == 0 IDENTICALLY!
    let c = 4.0_f64; // k = 1.0, peak amplitude = 2.0
    let k = 0.5 * c.sqrt();
    let mut max_pde_res = 0.0_f64;
    for ix in -20..=20 {
        let x = (ix as f64) * 0.25;
        let t = 0.7;
        let z = k * (x - c * t);
        let s = sech(z);
        let th = z.tanh();
        let u = 2.0 * k * k * s * s;
        let u_x = -4.0 * k.powi(3) * s * s * th;
        let u_t = 16.0 * k.powi(5) * s * s * th;
        let u_xxx = 4.0 * k.powi(5) * (-4.0 * s * s * th + 12.0 * s.powi(4) * th);
        let res = (u_t + 6.0 * u * u_x + u_xxx).abs();
        max_pde_res = max_pde_res.max(res);
    }

    // 2. Verify exact Gardner-Miura-Kruskal conserved integrals on [-20, 20] at t=0 and t=2.0:
    // Exact values for u = 2 k^2 sech^2(k(x-ct)) with k = 1 (c = 4):
    // I_1 = int u dx = 4 k = 4.0
    // I_2 = int u^2 dx = (16/3) k^3 = 16/3 = 5.33333333
    // I_3 = int (u^3 - 0.5 u_x^2) dx = (32/5) k^5? Let's compute exact analytic value:
    // int sech^6(z) dz = 16/15, int sech^4(z) tanh^2(z) dz = 4/15:
    // int u^3 = 8 k^5 * (16/15) = 128/15; int 0.5 u_x^2 = 0.5 * 16 k^5 * (4/15) = 32/15
    // => I_3 = (128 - 32)/15 * k^5 = 96/15 = 32/5 = 6.4 exact!
    let n_quad = 4000usize;
    let l = 20.0_f64;
    let dx = 2.0 * l / (n_quad as f64);
    let eval_invariants = |t: f64| -> (f64, f64, f64) {
        let (mut i1, mut i2, mut i3) = (0.0, 0.0, 0.0);
        for j in 0..n_quad {
            let x = -l + (j as f64 + 0.5) * dx;
            let z = k * (x - c * t);
            let s = sech(z);
            let th = z.tanh();
            let u = 2.0 * k * k * s * s;
            let ux = -4.0 * k.powi(3) * s * s * th;
            i1 += u * dx;
            i2 += u * u * dx;
            i3 += (u * u * u - 0.5 * ux * ux) * dx;
        }
        (i1, i2, i3)
    };
    let (i1_0, i2_0, i3_0) = eval_invariants(0.0);
    let (i1_2, i2_2, i3_2) = eval_invariants(2.0);
    let inv_err = (i1_0 - 4.0)
        .abs()
        .max((i2_0 - 16.0 / 3.0).abs())
        .max((i3_0 - 6.4).abs())
        .max((i1_2 - i1_0).abs())
        .max((i2_2 - i2_0).abs())
        .max((i3_2 - i3_0).abs());

    // 3. Honest Failure Wall: Linear Airy Dispersion (dropping nonlinearity 6 u u_x => u_t + u_xxx = 0)
    // Exact Fourier evolution of u(x,0) = 2 sech^2(x): F[u](xi) = 2 pi xi / sinh(pi xi / 2),
    // u_lin(x, t) = (1/(2 pi)) int F[u](xi) exp(i (xi x + xi^3 t)) dxi
    // At t = 2.0, soliton maintains peak = 2.000000 forever, whereas linear dispersion collapses peak!
    let mut peak_lin_t2 = 0.0_f64;
    let n_xi = 800usize;
    let xi_max = 12.0_f64;
    let dxi = 2.0 * xi_max / (n_xi as f64);
    for ix in -120..=120 {
        let x = (ix as f64) * 0.25;
        let mut re_sum = 0.0;
        for m in 0..n_xi {
            let xi = -xi_max + (m as f64 + 0.5) * dxi;
            let fhat = if xi.abs() < 1e-8 {
                4.0
            } else {
                2.0 * PI * xi / (0.5 * PI * xi).sinh()
            };
            let phase = xi * x + xi * xi * xi * 2.0;
            re_sum += fhat * phase.cos() * dxi;
        }
        let u_val = re_sum / (2.0 * PI);
        if u_val > peak_lin_t2 {
            peak_lin_t2 = u_val;
        }
    }
    let soliton_peak = kdv_soliton(c, c * 2.0, 2.0); // exact 2.0
    let peak_collapse_frac = 1.0 - peak_lin_t2 / soliton_peak;

    assert!(max_pde_res < 1e-13, "max_pde_res={}", max_pde_res);
    assert!(inv_err < 1e-9, "inv_err={}", inv_err);
    assert!((soliton_peak - 2.0).abs() < 1e-15);
    assert!(peak_lin_t2 < 1.15, "linear dispersion did not decay peak: {}", peak_lin_t2);
    assert!(peak_collapse_frac > 0.40);

    println!(
        "KDV_SOLITON_ORACLE PASS | max_pde_res={:.3e} I1={:.6} I2={:.6} I3={:.6} inv_err={:.3e} soliton_peak={:.6} | WALL_LINEAR_DISPERSION peak_lin_t2={:.6} collapse_frac={:.4}",
        max_pde_res, i1_0, i2_0, i3_0, inv_err, soliton_peak, peak_lin_t2, peak_collapse_frac
    );
}
