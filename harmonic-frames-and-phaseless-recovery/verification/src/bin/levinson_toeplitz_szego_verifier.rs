// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-6 #3: Levinson-Durbin O(N^2) Symmetric Positive-Definite Toeplitz Solver, Schur-Cohn
// Reflection-Coefficient Stability (|k_m| < 1 iff T_n > 0) & Honest Indefinite Breakdown Wall!

use std::time::Instant;

// Levinson-Durbin O(N^2) algorithm for symmetric Toeplitz T x = b where T_{ij} = r_{|i-j|} (r_0 > 0)
fn levinson_solve(r: &[f64], b: &[f64]) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let n = r.len();
    // Forward/backward Yule-Walker predictor coefficients a_m (length m) & reflection coeffs k_m
    let mut a = vec![0.0f64; n];
    let mut x = vec![0.0f64; n];
    let mut refl = Vec::with_capacity(n);
    let mut pred_err = Vec::with_capacity(n);

    let mut e = r[0];
    x[0] = b[0] / r[0];
    pred_err.push(e);

    for m in 1..n {
        // Compute reflection coefficient k_m for order m predictor
        let mut num = r[m];
        for j in 1..m {
            num += a[j] * r[m - j];
        }
        let km = -num / e;
        refl.push(km);
        let mut a_new = vec![0.0f64; m + 1];
        a_new[m] = km;
        for j in 1..m {
            a_new[j] = a[j] + km * a[m - j];
        }
        for j in 1..=m { a[j] = a_new[j]; }
        e *= 1.0 - km * km;
        pred_err.push(e);

        // Update solution x of size m + 1
        let mut dot = 0.0f64;
        for j in 0..m {
            dot += r[m - j] * x[j];
        }
        let alpha = (b[m] - dot) / e;
        for j in 0..m {
            x[j] += alpha * a[m - j];
        }
        x[m] = alpha;
    }
    (x, refl, pred_err)
}

fn dense_gauss(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> Vec<f64> {
    let n = b.len();
    for k in 0..n {
        let mut piv = k;
        for i in (k + 1)..n {
            if a[i][k].abs() > a[piv][k].abs() { piv = i; }
        }
        a.swap(k, piv);
        b.swap(k, piv);
        let diag = a[k][k];
        for i in (k + 1)..n {
            let f = a[i][k] / diag;
            for j in k..n { a[i][j] -= f * a[k][j]; }
            b[i] -= f * b[k];
        }
    }
    let mut x = vec![0.0f64; n];
    for i in (0..n).rev() {
        let mut s = b[i];
        for j in (i + 1)..n { s -= a[i][j] * x[j]; }
        x[i] = s / a[i][i];
    }
    x
}

fn main() {
    println!("=== WAVE-6 #3 ORACLE: LEVINSON-DURBIN O(N^2) TOEPLITZ, SCHUR STABILITY & SZEGO ===");

    // 1. SPD Kac-Murdock-Szego + AR(2) Toeplitz System (N = 256):
    // Compare O(N^2) Levinson-Durbin vs O(N^3) Gaussian Elimination!
    let n = 256usize;
    let mut r = vec![0.0f64; n];
    let mut b = vec![0.0f64; n];
    for k in 0..n {
        r[k] = 0.72f64.powi(k as i32) * (0.3 * (k as f64)).cos();
        b[k] = ((k as f64) * 0.17).sin() + 0.5 * ((k as f64) * 0.07).cos();
    }
    let mut mat = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        for j in 0..n {
            mat[i][j] = r[if i >= j { i - j } else { j - i }];
        }
    }

    let t0 = Instant::now();
    let (x_lev, refl, pe) = levinson_solve(&r, &b);
    let us_lev = t0.elapsed().as_secs_f64() * 1e6;

    let t1 = Instant::now();
    let x_gauss = dense_gauss(mat, b.clone());
    let us_gauss = t1.elapsed().as_secs_f64() * 1e6;

    let max_diff = x_lev.iter().zip(x_gauss.iter()).map(|(u, v)| (u - v).abs()).fold(0.0f64, f64::max);
    let max_refl = refl.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
    let schur_viol = refl.iter().filter(|&&v| v.abs() >= 1.0).count();
    let mono_viol = pe.windows(2).filter(|w| w[1] > w[0] + 1e-14).count();
    println!(
        "[1] SPD Toeplitz (N=256): Levinson={:.1} us vs Dense O(N^3)={:.1} us ({:.1}x speedup!) | max_err={:.2e} | max|k_m|={:.6} (<1, Schur viol={}, pe_mono_viol={})",
        us_lev, us_gauss, us_gauss / us_lev.max(0.1), max_diff, max_refl, schur_viol, mono_viol
    );

    // 2. Exact Szego Determinant / Prediction-Error Product Identity: det(T_n) = prod_{m=0}^{n-1} e_m!
    // Verify explicitly on N = 4 KMS Toeplitz r_k = rho^k (rho = 0.6) where det(T_4) = (1 - rho^2)^3 = 0.64^3 = 0.262144!
    let rho = 0.6f64;
    let r4 = [1.0, rho, rho * rho, rho * rho * rho];
    let b4 = [1.0, 0.0, 0.0, 0.0];
    let (_, _, pe4) = levinson_solve(&r4, &b4);
    let det_lev: f64 = pe4.iter().product();
    let det_exact = (1.0 - rho * rho).powi(3);
    println!(
        "[2] Szego Determinant Factorization (KMS N=4, rho=0.6): prod(e_m)={:.12} vs (1-rho^2)^3={:.12} (err={:.2e})",
        det_lev, det_exact, (det_lev - det_exact).abs()
    );

    // 3. Honest Non-PSD Indefinite Toeplitz Breakdown Wall (r = [1.0, 0.9, -0.5, 0.0] violates |k_2| < 1 -> e_2 < 0!):
    let r_bad = [1.0, 0.9, -0.5, 0.0];
    let (_, refl_bad, pe_bad) = levinson_solve(&r_bad, &b4);
    println!(
        "[3] Honest Indefinite Toeplitz Wall (r=[1, 0.9, -0.5, 0]): |k_2|={:.4} (>1!) => prediction variance e_2={:+.4} (<0, non-PSD!)",
        refl_bad[1].abs(), pe_bad[2]
    );
}
