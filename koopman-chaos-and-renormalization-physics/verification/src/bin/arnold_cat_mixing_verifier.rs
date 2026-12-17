// Pure-Rust exact numerical & integer oracle for Arnold's Cat Map (SL(2,Z) Hyperbolic Toral Automorphism),
// Golden-Ratio Lyapunov Exponent, Artin-Mazur Periodic Orbits (Lucas Numbers), and Discrete-Grid Recurrence Wall.
// Zero external crates, compiled with rustc -O.

use std::f64::consts::PI;

fn mat_mul_mod(a: [[u64; 2]; 2], b: [[u64; 2]; 2], m: u64) -> [[u64; 2]; 2] {
    [
        [(a[0][0] * b[0][0] + a[0][1] * b[1][0]) % m, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % m],
        [(a[1][0] * b[0][0] + a[1][1] * b[1][0]) % m, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % m],
    ]
}

fn mat_mul_i128(a: [[i128; 2]; 2], b: [[i128; 2]; 2]) -> [[i128; 2]; 2] {
    [
        [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
        [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
    ]
}

fn cat_period(n: u64) -> u64 {
    let a = [[2 % n, 1 % n], [1 % n, 1 % n]];
    let mut cur = a;
    let mut p = 1u64;
    while !(cur[0][0] == 1 && cur[0][1] == 0 && cur[1][0] == 0 && cur[1][1] == 1) {
        cur = mat_mul_mod(cur, a, n);
        p += 1;
        assert!(p <= 6 * n + 10, "period bound exceeded");
    }
    p
}

fn main() {
    // 1. Exact SL(2, Z) matrix A = [[2, 1], [1, 1]]:
    //    det(A) = 1, tr(A) = 3, eigenvalues lambda_+/- = (3 +/- sqrt(5)) / 2 = phi^(+/- 2)
    //    Lyapunov exponents = +/- 2 * ln(phi) = +/- 0.9624236501192069, KS entropy h_KS = 2 * ln(phi)
    let phi = 0.5 * (1.0 + 5.0_f64.sqrt());
    let lam_plus = 0.5 * (3.0 + 5.0_f64.sqrt());
    let lam_minus = 0.5 * (3.0 - 5.0_f64.sqrt());
    let phi_sq_err = (lam_plus - phi * phi).abs();
    let det_eig_err = (lam_plus * lam_minus - 1.0).abs();
    let h_ks_exact = 2.0 * phi.ln();

    // 2. Exact periodic orbit counts N_n = |det(A^n - I)| = tr(A^n) - 2 = L_{2n} - 2 (even Lucas numbers - 2!)
    //    Lucas sequence: L_0=2, L_1=1, L_2=3, L_4=7, L_6=18, L_8=47, L_10=123, L_12=322
    //    => N_1=1, N_2=5, N_3=16, N_4=45, N_5=121, N_6=320!
    let a_i = [[2i128, 1], [1, 1]];
    let mut ap = [[1i128, 0], [0, 1]];
    let lucas_even = [3i128, 7, 18, 47, 123, 322];
    let mut orbit_counts = [0i128; 6];
    for idx in 0..6 {
        ap = mat_mul_i128(ap, a_i);
        // det(A^n - I) = det(A^n) - tr(A^n) + 1 = 2 - tr(A^n) => |det| = tr(A^n) - 2
        let det_am_i = (ap[0][0] - 1) * (ap[1][1] - 1) - ap[0][1] * ap[1][0];
        let n_orbits = det_am_i.abs();
        orbit_counts[idx] = n_orbits;
        assert_eq!(n_orbits, lucas_even[idx] - 2);
    }

    // 3. Exact Fourier-mode exponential mixing on continuous torus T^2:
    //    Take f(x, y) = cos(2*pi*x) (modes +-(1,0)) and g(x, y) = cos(2*pi*(x + y)) (modes +-(1,1)).
    //    Under T^n, mode k0 = (1, 0) maps to (A^T)^n k0 = (F_{2n+1}, F_{2n}).
    //    For n = 0: <(1,0), (1,1)> modes don't overlap; wait: take g(x,y) = cos(2*pi*(2x + y)) = mode (2,1) = A^T (1,0)!
    //    Then <f o T^n, g> = 1/2 ONLY at n = 1, and is EXACTLY 0 for ALL n >= 2 (super-exponential mixing for trig polys)!
    //    Verify numerically by 64x64 quadrature on T^2 for n = 1 (exact 0.5) and n = 2..6 (exact 0.0 < 1e-14)!
    let mut corr = [0.0_f64; 6];
    let g_n = 64usize;
    for n_step in 1..=6 {
        // Compute (A^T)^n = A^n (since A is symmetric!)
        let mut an = [[1i128, 0], [0, 1]];
        for _ in 0..n_step { an = mat_mul_i128(an, a_i); }
        let k_x = an[0][0] as f64;
        let k_y = an[0][1] as f64;
        let mut sum = 0.0;
        for ix in 0..g_n {
            let x = (ix as f64) / (g_n as f64);
            for iy in 0..g_n {
                let y = (iy as f64) / (g_n as f64);
                let f_tn = (2.0 * PI * (k_x * x + k_y * y)).cos();
                let g_val = (2.0 * PI * (2.0 * x + y)).cos();
                sum += f_tn * g_val;
            }
        }
        corr[n_step - 1] = sum / ((g_n * g_n) as f64);
    }
    let corr1_err = (corr[0] - 0.5).abs();
    let corr_tail_max = corr[1..6].iter().map(|v| v.abs()).fold(0.0_f64, f64::max);

    // 4. HONEST FAILURE WALL: Discrete Pixel-Torus Poincare Recurrence (Dyson-Falk Periodicity)!
    //    On the finite rational lattice (Z / N Z)^2, Arnold's cat map is strictly PERIODIC with period Pi(N):
    //    Pi(10) = 30, Pi(12) = 12, Pi(100) = 150!
    //    Applying A^{Pi(100)} to an entire 100x100 discrete state vector restores EVERY pixel to its EXACT initial value (0 error!),
    //    completely defeating continuous-torus mixing on finite lattices!
    let p10 = cat_period(10);
    let p12 = cat_period(12);
    let p100 = cat_period(100);
    // Verify exact pixel restoration at t = Pi(10) = 30 on all 100 points of (Z/10Z)^2
    let mut restored_mismatch = 0usize;
    for x0 in 0..10u64 {
        for y0 in 0..10u64 {
            let (mut x, mut y) = (x0, y0);
            for _ in 0..p10 {
                let nx = (2 * x + y) % 10;
                let ny = (x + y) % 10;
                x = nx; y = ny;
            }
            if x != x0 || y != y0 { restored_mismatch += 1; }
        }
    }

    println!("=== ARNOLD CAT MAP MIXING & DISCRETE RECURRENCE WALL ORACLE ===");
    println!("lam+ = {:.12}, phi^2 = {:.12}, err = {:.3e}, det_err = {:.3e}, h_KS = {:.12}",
             lam_plus, phi * phi, phi_sq_err, det_eig_err, h_ks_exact);
    println!("periodic_orbits N_1..6 = {:?} (exact Lucas L_{{2n}} - 2)", orbit_counts);
    println!("mixing_corr: n=1 -> {:.12} (err={:.3e}), max|n=2..6| = {:.3e}", corr[0], corr1_err, corr_tail_max);
    println!("wall_discrete_periods: Pi(10)={}, Pi(12)={}, Pi(100)={}, exact_10x10_mismatch={}",
             p10, p12, p100, restored_mismatch);

    assert!(phi_sq_err < 1.0e-15);
    assert!(det_eig_err < 1.0e-15);
    assert!(corr1_err < 1.0e-14);
    assert!(corr_tail_max < 1.0e-14);
    assert_eq!(p10, 30);
    assert_eq!(p12, 12);
    assert_eq!(p100, 150);
    assert_eq!(restored_mismatch, 0);
    println!("ALL ARNOLD CAT MAP & DISCRETE RECURRENCE WALL CHECKS PASSED");
}
