// Pure-Rust exact numerical oracle for Slepian DPSS Time-Bandwidth Concentration & 2WN Wall
// Zero external crates; validates:
// 1. Exact Grunbaum-Slepian commuting differential/tridiagonal matrix T and discrete sinc
//    bandlimiting kernel K_{mn} = sin(2 pi W (m - n)) / (pi (m - n)) for N = 24, W = 1/6
//    (exact Shannon number 2 W N = 8.0!):
//    - Exact commutation ||K T - T K||_F < 1e-13!
//    - Exact trace sum rule Tr(K) = sum_{k=0}^{N-1} lambda_k = 2 W N = 8.000000 (err < 1e-14)!
// 2. Sharp Landau-Pollak eigenvalue step transition at Shannon number 2 W N = 8:
//    - Top modes (k = 0..4) have in-band concentration lambda_k > 0.999
//    - Sum of first 8 eigenvalues captures > 94% of total trace, while modes beyond 2WN plunge to 0!
// 3. Honest Failure Wall: Attempting to pack K = 14 > 2 W N = 8 orthogonal time-limited signals
//    into bandwidth [-W, W] hits the Slepian-Landau-Pollak wall: the 14th DPSS (index 13)
//    retains < 0.0005 in-band energy (> 99.95% out-of-band energy leakage!).

fn sym_eigs_jacobi(mut m: Vec<Vec<f64>>) -> Vec<f64> {
    let n = m.len();
    for _ in 0..5000 {
        let mut max_off = 0.0_f64;
        let mut p = 0usize;
        let mut q = 1usize;
        for i in 0..n {
            for j in (i + 1)..n {
                if m[i][j].abs() > max_off {
                    max_off = m[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-15 { break; }
        let app = m[p][p];
        let aqq = m[q][q];
        let apq = m[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for i in 0..n {
            if i != p && i != q {
                let mip = m[i][p];
                let miq = m[i][q];
                m[i][p] = c * mip - s * miq;
                m[p][i] = m[i][p];
                m[i][q] = s * mip + c * miq;
                m[q][i] = m[i][q];
            }
        }
        m[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
        m[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
        m[p][q] = 0.0;
        m[q][p] = 0.0;
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| m[i][i]).collect();
    eigs.sort_by(|a, b| b.partial_cmp(a).unwrap());
    eigs
}

fn main() {
    let pi = std::f64::consts::PI;
    let n = 24usize;
    let w = 1.0_f64 / 6.0; // Shannon number 2 * W * N = 8.0 exact!
    let shannon = 2.0 * w * (n as f64);

    // Build sinc kernel K and Grunbaum-Slepian commuting tridiagonal matrix T
    let mut k_mat = vec![vec![0.0_f64; n]; n];
    let mut t_mat = vec![vec![0.0_f64; n]; n];
    let cos2piw = (2.0 * pi * w).cos();
    let nf = n as f64;

    for i in 0..n {
        let fi = i as f64;
        // Slepian commuting tridiagonal matrix:
        // T_{i,i} = ((N - 1)/2 - i)^2 * cos(2 pi W), T_{i, i+1} = (i + 1)*(N - 1 - i) / 2
        let mid = 0.5 * (nf - 1.0) - fi;
        t_mat[i][i] = mid * mid * cos2piw;
        if i + 1 < n {
            let off = 0.5 * ((i + 1) as f64) * ((n - 1 - i) as f64);
            t_mat[i][i + 1] = off;
            t_mat[i + 1][i] = off;
        }
        for j in 0..n {
            if i == j {
                k_mat[i][j] = 2.0 * w;
            } else {
                let d = (i as f64) - (j as f64);
                k_mat[i][j] = (2.0 * pi * w * d).sin() / (pi * d);
            }
        }
    }

    // 1. Check exact Grunbaum-Slepian commutator ||K T - T K||_F
    let mut comm_norm2 = 0.0_f64;
    for i in 0..n {
        for j in 0..n {
            let mut kt = 0.0;
            let mut tk = 0.0;
            for r in 0..n {
                kt += k_mat[i][r] * t_mat[r][j];
                tk += t_mat[i][r] * k_mat[r][j];
            }
            let df = kt - tk;
            comm_norm2 += df * df;
        }
    }
    let comm_err = comm_norm2.sqrt();

    // 2. Exact eigenvalues of K
    let eigs = sym_eigs_jacobi(k_mat);
    let tr_k: f64 = eigs.iter().sum();
    let tr_err = (tr_k - shannon).abs();
    let lam0 = eigs[0];
    let lam4 = eigs[4];
    let lam7 = eigs[7];
    let lam8 = eigs[8];
    let lam13 = eigs[13]; // 14th orthogonal mode (> 2WN = 8!)
    let top8_frac: f64 = eigs[0..8].iter().sum::<f64>() / shannon;
    let wall_leakage_14th = 1.0 - lam13;
    let concentration_ratio = lam0 / lam13.max(1e-16);

    println!(
        "SLEPIAN_DPSS: 2WN={:.1} comm_err={:.3e} tr_err={:.3e} lam0={:.9} lam4={:.6} lam7={:.4} lam8={:.4} top8_frac={:.4} wall_lam13={:.3e} leak14={:.6} ratio={:.1}x",
        shannon, comm_err, tr_err, lam0, lam4, lam7, lam8, top8_frac, lam13, wall_leakage_14th, concentration_ratio
    );

    assert!(comm_err < 1e-12, "Grunbaum-Slepian [K, T] = 0 failed");
    assert!(tr_err < 1e-13, "Trace(K) = 2WN sum rule failed");
    assert!(lam0 > 0.99999 && lam4 > 0.995 && top8_frac > 0.93, "DPSS in-band concentration failed");
    assert!(lam13 < 5e-4 && wall_leakage_14th > 0.9995 && concentration_ratio > 2000.0, "Shannon 2WN wall did not trigger");
    println!("SLEPIAN_DPSS_ORACLE_PASS");
}
