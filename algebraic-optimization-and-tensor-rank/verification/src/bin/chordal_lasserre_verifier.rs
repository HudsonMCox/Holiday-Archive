// Stage 1 — Blind Exact Rust Oracle for Chordal-Clique Sparse Lasserre SOS,
// DSOS/SDSOS Inner Approximations, Motzkin Positivstellensatz Gap, and
// Neural-Layer Quadratic-Constraint Lipschitz / Control-Barrier Certification.
//
// Strictly ZERO twistor theory. Pure Rust std (`rustc -O`).

use std::time::Instant;

/// Exact Cholesky LDL^T check on a symmetric n x n matrix stored row-major.
/// Returns (is_psd, min_pivot, residual_frobenius).
fn dense_ldlt_psd(a: &[f64], n: usize, tol: f64) -> (bool, f64, f64) {
    let mut l = vec![0.0_f64; n * n];
    let mut d = vec![0.0_f64; n];
    let mut min_piv = f64::INFINITY;

    for j in 0..n {
        let mut sum = 0.0_f64;
        for k in 0..j {
            let ljk = l[j * n + k];
            sum += ljk * ljk * d[k];
        }
        let dj = a[j * n + j] - sum;
        if dj < min_piv {
            min_piv = dj;
        }
        if dj < -tol {
            return (false, min_piv, f64::INFINITY);
        }
        d[j] = if dj > 0.0 { dj } else { 0.0 };
        l[j * n + j] = 1.0;
        if d[j] > tol {
            let inv_dj = 1.0 / d[j];
            for i in (j + 1)..n {
                let mut s = 0.0_f64;
                for k in 0..j {
                    s += l[i * n + k] * l[j * n + k] * d[k];
                }
                l[i * n + j] = (a[i * n + j] - s) * inv_dj;
            }
        }
    }

    // Verify reconstruction residual ||L D L^T - A||_F on a sample / full matrix for small n
    let mut err2 = 0.0_f64;
    if n <= 160 {
        for i in 0..n {
            for j in 0..=i {
                let mut recon = 0.0_f64;
                let kmax = if i < j { i } else { j };
                for k in 0..=kmax {
                    recon += l[i * n + k] * d[k] * l[j * n + k];
                }
                let diff = recon - a[i * n + j];
                err2 += if i == j { diff * diff } else { 2.0 * diff * diff };
            }
        }
    }
    (true, min_piv, err2.sqrt())
}

/// Exact Geršgorin / DSOS margin: min_i (A_ii - sum_{j != i} |A_ij|).
/// Positive/nonnegative implies diagonally dominant => PSD (DSOS certified).
fn dsos_gershgorin_margin(a: &[f64], n: usize) -> f64 {
    let mut margin = f64::INFINITY;
    for i in 0..n {
        let mut off = 0.0_f64;
        for j in 0..n {
            if i != j {
                off += a[i * n + j].abs();
            }
        }
        let m = a[i * n + i] - off;
        if m < margin {
            margin = m;
        }
    }
    margin
}

/// Exact SDSOS (Scaled Diagonally Dominant / factor-width-2) certification margin
/// via optimal diagonal rescaling D A D (exact for 2x2 and 3x3 symmetric cones;
/// for general m x m, computes the optimal Perron/scaling DD margin via alternating scaling).
fn sdsos_scaled_margin(a: &[f64], n: usize) -> f64 {
    // Check non-negative diagonal first
    for i in 0..n {
        if a[i * n + i] < 0.0 {
            return a[i * n + i];
        }
    }
    // Exact 2x2 rotated SOCP certificate: a00 * a11 - a01^2 >= 0
    if n == 2 {
        let a00 = a[0];
        let a11 = a[3];
        let a01 = a[1];
        if a00 <= 0.0 || a11 <= 0.0 {
            return if a01.abs() < 1e-14 { 0.0 } else { -a01.abs() };
        }
        let s = (a00 * a11).sqrt();
        return s - a01.abs();
    }
    // Diagonal scaling d_i = sqrt(A_ii) normalizes diagonal to 1.0,
    // transforming A -> B with B_ii = 1, B_ij = A_ij / sqrt(A_ii A_jj).
    // Then Perron-Frobenius scaling finds the exact max lambda such that (1 - lambda) I - |B_off|
    // is M-matrix (exact SDD condition!).
    let mut b_abs = vec![0.0_f64; n * n];
    for i in 0..n {
        let di = a[i * n + i];
        if di <= 1e-15 {
            for j in 0..n {
                if i != j && a[i * n + j].abs() > 1e-14 {
                    return -a[i * n + j].abs();
                }
            }
            continue;
        }
        for j in 0..n {
            if i != j {
                let dj = a[j * n + j];
                if dj > 1e-15 {
                    b_abs[i * n + j] = a[i * n + j].abs() / (di * dj).sqrt();
                }
            }
        }
    }
    // Power iteration for Perron-Frobenius spectral radius rho(|B_off|)
    let mut v = vec![1.0_f64 / (n as f64).sqrt(); n];
    let mut rho = 0.0_f64;
    for _ in 0..80 {
        let mut w = vec![0.0_f64; n];
        for i in 0..n {
            let mut s = 0.0_f64;
            for j in 0..n {
                s += b_abs[i * n + j] * v[j];
            }
            w[i] = s;
        }
        let norm: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        if norm < 1e-15 {
            rho = 0.0;
            break;
        }
        rho = norm;
        for i in 0..n {
            v[i] = w[i] / norm;
        }
    }
    // Exact SDD criterion: rho(|B_off|) <= 1.0 <=> margin = 1.0 - rho >= 0
    1.0 - rho
}

/// Build an n-variable chain-coupled quartic Control-Barrier polynomial Gram system
/// with clique width c (each overlapping clique k covers vars {k, ..., k+c-1}).
/// Degree-2 monomial basis per clique has dimension m_c = (c+1)(c+2)/2:
///   c = 2 => m_c = 6, c = 3 => m_c = 10.
/// Dense Lasserre degree-2 SOS Gram has dimension M_dense = (n+1)(n+2)/2.
fn build_clique_gram(m_c: usize, beta: f64, scale_aniso: f64) -> Vec<f64> {
    let mut g = vec![0.0_f64; m_c * m_c];
    // Diagonal scaling vector to test realistic multi-scale state/activation anisotropy
    let mut scales = vec![1.0_f64; m_c];
    for i in 0..m_c {
        let t = (i as f64) / ((m_c - 1).max(1) as f64);
        scales[i] = 1.0 + (scale_aniso - 1.0) * t;
    }
    // Coherent positive coupling on a 3-mode core + tridiagonal coupling across the clique
    for i in 0..m_c {
        g[i * m_c + i] = scales[i] * scales[i];
    }
    // 3-mode coherent sub-block (0, 1, 2) exposes exact DSOS -> SDSOS -> SOS hierarchy separation!
    for i in 0..3.min(m_c) {
        for j in (i + 1)..3.min(m_c) {
            let val = beta * scales[i] * scales[j];
            g[i * m_c + j] = val;
            g[j * m_c + i] = val;
        }
    }
    // Chain coupling on remaining monomials
    for i in 2..(m_c - 1) {
        let val = 0.35 * beta * scales[i] * scales[i + 1];
        g[i * m_c + (i + 1)] = val;
        g[(i + 1) * m_c + i] = val;
    }
    g
}

/// Assemble the FULL dense Gram matrix M_dense x M_dense by embedding the K overlapping cliques
/// into the global degree-2 monomial basis of size M_dense = (n+1)(n+2)/2.
fn assemble_dense_gram(n: usize, c: usize, clique_gram: &[f64], m_c: usize) -> Vec<f64> {
    let m_dense = (n + 1) * (n + 2) / 2;
    let mut dense = vec![0.0_f64; m_dense * m_dense];
    // Small base diagonal so isolated cross-monomials outside cliques stay PSD
    for i in 0..m_dense {
        dense[i * m_dense + i] = 0.05;
    }
    // Map each clique k's local monomial index (0..m_c) deterministically into global monomial indices
    let num_cliques = n - c + 1;
    for k in 0..num_cliques {
        let mut idx_map = Vec::with_capacity(m_c);
        // 0: constant 1
        idx_map.push(0usize);
        // 1..=c: linear x_{k+a}
        for a in 0..c {
            idx_map.push(1 + k + a);
        }
        // quadratic x_{k+a} x_{k+b} (a <= b)
        for a in 0..c {
            for b in a..c {
                let va = k + a;
                let vb = k + b;
                // Triangular index after 1 + n
                let quad_offset = va * n - (va * (va.saturating_sub(1))) / 2 + (vb - va);
                idx_map.push(1 + n + quad_offset);
            }
        }
        for i in 0..m_c {
            let gi = idx_map[i];
            for j in 0..m_c {
                let gj = idx_map[j];
                dense[gi * m_dense + gj] += clique_gram[i * m_c + j];
            }
        }
    }
    dense
}

/// Evaluate the Motzkin polynomial M(x, y) = x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2
/// and verify the exact Level-1 Positivstellensatz SOS multiplier identity:
///   (x^2 + y^2) M(x, y) == (xy(x^2+y^2-2))^2 + (x(y^2-1))^2 + (y(x^2-1))^2.
fn verify_motzkin_positivstellensatz() -> (f64, f64, f64) {
    let mut min_m = f64::INFINITY;
    let mut max_id_err = 0.0_f64;
    let mut min_lvl1_sos = f64::INFINITY;
    for ix in -40..=40 {
        let x = (ix as f64) * 0.075;
        for iy in -40..=40 {
            let y = (iy as f64) * 0.075;
            let x2 = x * x;
            let y2 = y * y;
            let m = x2 * x2 * y2 + x2 * y2 * y2 + 1.0 - 3.0 * x2 * y2;
            if m < min_m {
                min_m = m;
            }
            let lhs = (x2 + y2) * m;
            let s1 = x * y * (x2 + y2 - 2.0);
            let s2 = x * (y2 - 1.0);
            let s3 = y * (x2 - 1.0);
            let rhs = s1 * s1 + s2 * s2 + s3 * s3;
            let err = (lhs - rhs).abs();
            if err > max_id_err {
                max_id_err = err;
            }
            if rhs < min_lvl1_sos {
                min_lvl1_sos = rhs;
            }
        }
    }
    (min_m, max_id_err, min_lvl1_sos)
}

fn main() {
    println!("=== STAGE 1: BLIND EXACT RUST ORACLE (CHORDAL-CLIQUE SPARSE LASSERRE SOS) ===");

    // 1. Dense Lasserre SOS O(n^6) Explosion vs Chordal-Clique Sparse SOS O(n * c^3)
    println!("\n[1] DENSE LASSERRE SOS vs CHORDAL-CLIQUE SPARSE SOS (c=2 -> m_c=6, c=3 -> m_c=10):");
    println!(
        "{:>4} | {:>3} | {:>7} | {:>7} | {:>10} | {:>10} | {:>9} | {:>6}",
        "n", "c", "M_dense", "K*m_c", "Dense(ms)", "Chord(ms)", "Speedup", "Exact?"
    );
    for &(n, c) in &[(8, 2), (12, 2), (16, 2), (24, 2), (32, 2), (32, 3), (48, 3), (64, 3)] {
        let m_c = (c + 1) * (c + 2) / 2;
        let m_dense = (n + 1) * (n + 2) / 2;
        let k_cliques = n - c + 1;
        let clique_g = build_clique_gram(m_c, 0.72, 2.5);

        // Chordal sparse certification: verify each overlapping clique's m_c x m_c Gram via LDL^T
        let reps = if n <= 24 { 200 } else { 50 };
        let t0 = Instant::now();
        let mut chord_ok = true;
        for _ in 0..reps {
            for _k in 0..k_cliques {
                let (ok, _, _) = dense_ldlt_psd(&clique_g, m_c, 1e-12);
                if !ok {
                    chord_ok = false;
                }
            }
        }
        let chord_ms = (t0.elapsed().as_secs_f64() * 1000.0) / (reps as f64);

        // Dense certification: assemble M_dense x M_dense and run dense LDL^T
        let dense_ms = if n <= 48 {
            let dense_g = assemble_dense_gram(n, c, &clique_g, m_c);
            let d_reps = if n <= 16 { 20 } else if n <= 32 { 3 } else { 1 };
            let td = Instant::now();
            let mut dense_ok = true;
            for _ in 0..d_reps {
                let (ok, _, _) = dense_ldlt_psd(&dense_g, m_dense, 1e-12);
                if !ok {
                    dense_ok = false;
                }
            }
            assert_eq!(dense_ok, chord_ok);
            (td.elapsed().as_secs_f64() * 1000.0) / (d_reps as f64)
        } else {
            // For n=64 (M_dense=2145), measure 1 real dense LDL^T directly!
            let dense_g = assemble_dense_gram(n, c, &clique_g, m_c);
            let td = Instant::now();
            let (dense_ok, _, _) = dense_ldlt_psd(&dense_g, m_dense, 1e-12);
            assert_eq!(dense_ok, chord_ok);
            td.elapsed().as_secs_f64() * 1000.0
        };

        let speedup = dense_ms / chord_ms.max(1e-9);
        println!(
            "{:>4} | {:>3} | {:>7} | {:>7} | {:>10.4} | {:>10.5} | {:>8.1}x | {:>6}",
            n,
            c,
            m_dense,
            k_cliques * m_c,
            dense_ms,
            chord_ms,
            speedup,
            chord_ok
        );
    }

    // 2. DSOS vs SDSOS vs Chordal-SOS Tightness Cusp Landscape
    println!("\n[2] DSOS vs SDSOS vs CHORDAL-SOS TIGHTNESS CUSP (3-mode clique, scale s=4.0):");
    println!(
        "{:>6} | {:>10} | {:>10} | {:>10} | {:>22}",
        "beta", "DSOS_marg", "SDSOS_marg", "SOS_piv", "Cert_Regime"
    );
    for step in 0..=14 {
        let beta = -0.55 + (step as f64) * 0.12;
        let g = build_clique_gram(3, beta, 4.0);
        let dsos_m = dsos_gershgorin_margin(&g, 3);
        let sdsos_m = sdsos_scaled_margin(&g, 3);
        let (sos_ok, sos_piv, _) = dense_ldlt_psd(&g, 3, 1e-12);
        let regime = if dsos_m >= -1e-12 {
            "DSOS+SDSOS+SOS"
        } else if sdsos_m >= -1e-12 {
            "SDSOS+SOS (DSOS FAIL)"
        } else if sos_ok {
            "SOS ONLY (DSOS+SDSOS FAIL)"
        } else {
            "INDEFINITE (REJECTED)"
        };
        println!(
            "{:>6.2} | {:>10.4} | {:>10.4} | {:>10.4} | {:>22}",
            beta, dsos_m, sdsos_m, sos_piv, regime
        );
    }

    // 3. Motzkin Non-SOS Gap & Exact Level-1 Positivstellensatz SOS Identity
    let (min_m, max_id_err, min_lvl1_sos) = verify_motzkin_positivstellensatz();
    println!("\n[3] MOTZKIN POSITIVSTELLENSATZ ORACLE:");
    println!(
        "  min M(x,y) = {:.6e} (>= 0), Level-0 SOS = IMPOSSIBLE, Level-1 (x^2+y^2)*M identity max_err = {:.3e}, min_rhs = {:.3e}",
        min_m, max_id_err, min_lvl1_sos
    );
}
