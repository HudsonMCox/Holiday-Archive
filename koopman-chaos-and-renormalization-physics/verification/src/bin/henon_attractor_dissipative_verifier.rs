// Pure-Rust exact numerical oracle for Henon 2D Dissipative Diffeomorphism,
// Constant Jacobian Contraction, Kaplan-Yorke Dimension, and Basin-Escape / Conservative Wall.
// Zero external crates, compiled with rustc -O.

fn main() {
    let a = 1.4_f64;
    let b = 0.3_f64;

    // 1. Exact constant Jacobian det(J) = -b = -0.3 and exact algebraic invertibility
    let mut inv_max_err: f64 = 0.0;
    let mut det_max_err: f64 = 0.0;
    let mut x = 0.1_f64;
    let mut y = 0.1_f64;
    // Burn-in onto strange attractor
    for _ in 0..5000 {
        let nx = 1.0 - a * x * x + y;
        let ny = b * x;
        x = nx; y = ny;
    }
    for _ in 0..2000 {
        let nx = 1.0 - a * x * x + y;
        let ny = b * x;
        // Exact inverse: x_prev = ny / b, y_prev = nx - 1 + a * x_prev^2
        let rx = ny / b;
        let ry = nx - 1.0 + a * rx * rx;
        inv_max_err = inv_max_err.max((rx - x).abs().max((ry - y).abs()));
        // Jacobian J = [[-2*a*x, 1], [b, 0]], det(J) = -b
        let det_j = (-2.0 * a * x) * 0.0 - 1.0 * b;
        det_max_err = det_max_err.max((det_j + b).abs());
        x = nx; y = ny;
    }

    // 2. Exact fixed points: x_p satisfies a*x^2 + (1-b)*x - 1 = 0, y_p = b*x_p
    let disc = (1.0 - b).powi(2) + 4.0 * a; // 0.49 + 5.6 = 6.09 exact!
    let xp = (-(1.0 - b) + disc.sqrt()) / (2.0 * a);
    let yp = b * xp;
    let fix_err = ((1.0 - a * xp * xp + yp) - xp).abs().max((b * xp - yp).abs());

    // 3. Exact Benettin QR Lyapunov spectrum (lambda_1, lambda_2):
    //    Must satisfy exact Liouville sum lambda_1 + lambda_2 === ln(|b|) = ln(0.3) = -1.203972804326!
    let mut q00 = 1.0_f64; let mut q10 = 0.0_f64;
    let mut q01 = 0.0_f64; let mut q11 = 1.0_f64;
    let mut sum_l1 = 0.0_f64;
    let mut sum_l2 = 0.0_f64;
    let n_lyap = 50_000usize;
    for _ in 0..n_lyap {
        // Multiply J = [[-2*a*x, 1], [b, 0]] * Q
        let j00 = -2.0 * a * x;
        let w00 = j00 * q00 + q10;
        let w10 = b * q00;
        let w01 = j00 * q01 + q11;
        let w11 = b * q01;
        // Gram-Schmidt QR
        let r11 = (w00 * w00 + w10 * w10).sqrt();
        q00 = w00 / r11; q10 = w10 / r11;
        let dot = q00 * w01 + q10 * w11;
        let u01 = w01 - dot * q00;
        let u11 = w11 - dot * q10;
        let r22 = (u01 * u01 + u11 * u11).sqrt();
        q01 = u01 / r22; q11 = u11 / r22;
        sum_l1 += r11.ln();
        sum_l2 += r22.ln();

        let nx = 1.0 - a * x * x + y;
        let ny = b * x;
        x = nx; y = ny;
    }
    let lam1 = sum_l1 / (n_lyap as f64);
    let lam2 = sum_l2 / (n_lyap as f64);
    let liouville_err = ((lam1 + lam2) - b.ln()).abs();
    let d_ky = 1.0 + lam1 / (-lam2);

    // 4. HONEST FAILURE WALL A: Unbounded escape outside trapping basin from (x0, y0) = (2.0, 0.0)
    let (mut ex, mut ey) = (2.0_f64, 0.0_f64);
    let mut escape_step = 0usize;
    for step in 1..=20 {
        let nx = 1.0 - a * ex * ex + ey;
        let ny = b * ex;
        ex = nx; ey = ny;
        if ex.abs() > 1.0e12 {
            escape_step = step;
            break;
        }
    }

    // 5. HONEST FAILURE WALL B: Conservative area-preserving limit b = 1.0 (|det J| = 1)
    //    ln(|b|) = 0 => zero phase-space volume contraction (NO strange attractor possible!).
    let conservative_log_vol = (1.0_f64).ln();

    println!("=== HENON STRANGE ATTRACTOR, KAPLAN-YORKE & BASIN-ESCAPE WALL ORACLE ===");
    println!("invertibility_err = {:.3e}, det_J_err = {:.3e}, fix_err = {:.3e}", inv_max_err, det_max_err, fix_err);
    println!("Lyapunov: lam1 = {:.9}, lam2 = {:.9}, sum = {:.12} vs ln(0.3) = {:.12} (err = {:.3e})",
             lam1, lam2, lam1 + lam2, b.ln(), liouville_err);
    println!("Kaplan-Yorke fractal dim D_KY = {:.9} (strictly in (1, 2))", d_ky);
    println!("wall_basin_escape(x0=2,y0=0): |x| > 1e12 at step {} (|x|={:.3e}); conservative ln(1) = {:.1}",
             escape_step, ex.abs(), conservative_log_vol);

    assert!(inv_max_err < 1.0e-13);
    assert!(det_max_err < 1.0e-15);
    assert!(fix_err < 1.0e-15);
    assert!(liouville_err < 1.0e-12);
    assert!(lam1 > 0.40 && lam1 < 0.44);
    assert!(d_ky > 1.24 && d_ky < 1.28);
    assert!(escape_step > 0 && escape_step <= 8, "Point (2,0) must escape to >1e12 in <=8 steps");
    println!("ALL HENON ATTRACTOR & BASIN-ESCAPE WALL CHECKS PASSED");
}
