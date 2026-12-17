// Pure-Rust exact numerical oracle for Hamburger Moment Problem & Hankel Positivity Wall
// Zero external crates; validates:
// 1. Exact Gaussian standard normal moments m_{2k} = (2k-1)!! (m_0..m_8 = [1,0,1,0,3,0,15,0,105]):
//    leading principal Hankel determinants det(H_k) = prod_{j=0}^k j! = [1, 1, 2, 12, 288]
//    verified via exact Gaussian elimination to < 1e-12!
// 2. Exact Stieltjes exponential measure (e^{-x} on [0, inf), m_k = k! = [1,1,2,6,24,120,720]):
//    leading principal Hankel determinants det(H_k) = prod_{j=0}^k (j!)^2 = [1, 1, 4, 144] to < 1e-11!
// 3. Honest Failure Wall: Sub-Gaussian-violating moment sequence [1, 0, 1, 0, 0.5] violates
//    kurtosis >= 1 (m_4 * m_0 - m_2^2 = 0.5 - 1 = -0.5 < 0), giving det(H_2) = -0.500000 < 0
//    and negative quadratic form c^T H_2 c = -0.5 for c = [-1, 0, 1] (no positive Borel measure exists!).

fn det_gauss(mut a: Vec<Vec<f64>>) -> f64 {
    let n = a.len();
    let mut det = 1.0_f64;
    for i in 0..n {
        let mut piv = i;
        for r in (i + 1)..n {
            if a[r][i].abs() > a[piv][i].abs() { piv = r; }
        }
        if a[piv][i].abs() < 1e-15 { return 0.0; }
        if piv != i {
            a.swap(i, piv);
            det = -det;
        }
        let d = a[i][i];
        det *= d;
        for r in (i + 1)..n {
            let f = a[r][i] / d;
            for c in i..n { a[r][c] -= f * a[i][c]; }
        }
    }
    det
}

fn hankel_det(m: &[f64], k: usize) -> f64 {
    let sz = k + 1;
    let mut h = vec![vec![0.0_f64; sz]; sz];
    for i in 0..sz {
        for j in 0..sz {
            h[i][j] = m[i + j];
        }
    }
    det_gauss(h)
}

fn main() {
    // 1. Gaussian N(0, 1) moments m_0..m_8: det(H_k) = prod_{j=0}^k j! = [1, 1, 2, 12, 288]
    let m_gauss = [1.0_f64, 0.0, 1.0, 0.0, 3.0, 0.0, 15.0, 0.0, 105.0];
    let exact_g_dets = [1.0_f64, 1.0, 2.0, 12.0, 288.0];
    let mut g_max_err = 0.0_f64;
    for k in 0..=4 {
        let d = hankel_det(&m_gauss, k);
        g_max_err = g_max_err.max((d - exact_g_dets[k]).abs());
    }

    // 2. Exponential Stieltjes measure m_k = k!: det(H_k) = prod_{j=0}^k (j!)^2 = [1, 1, 4, 144]
    let m_exp = [1.0_f64, 1.0, 2.0, 6.0, 24.0, 120.0, 720.0];
    let exact_e_dets = [1.0_f64, 1.0, 4.0, 144.0];
    let mut e_max_err = 0.0_f64;
    for k in 0..=3 {
        let d = hankel_det(&m_exp, k);
        e_max_err = e_max_err.max((d - exact_e_dets[k]).abs());
    }

    // 3. Honest Failure Wall: Impossible moments [1, 0, 1, 0, 0.5] (kurtosis = 0.5 < 1!)
    let m_bad = [1.0_f64, 0.0, 1.0, 0.0, 0.5];
    let wall_det_h2 = hankel_det(&m_bad, 2); // exact -0.5!
    // Witness polynomial p(x) = x^2 - 1 (c = [-1, 0, 1]): integral p(x)^2 dmu = m_4 - 2 m_2 + m_0 = 0.5 - 2 + 1 = -0.5 < 0!
    let wall_quad_witness = m_bad[4] - 2.0 * m_bad[2] + m_bad[0];

    println!(
        "HAMBURGER_HANKEL: g_max_err={:.3e} g_det4={:.1} e_max_err={:.3e} e_det3={:.1} wall_det_h2={:.6} wall_quad={:.6}",
        g_max_err, exact_g_dets[4], e_max_err, exact_e_dets[3], wall_det_h2, wall_quad_witness
    );

    assert!(g_max_err < 1e-11, "Gaussian Hankel determinants failed");
    assert!(e_max_err < 1e-11, "Exponential Stieltjes Hankel determinants failed");
    assert!((wall_det_h2 + 0.5).abs() < 1e-14 && (wall_quad_witness + 0.5).abs() < 1e-14, "Negative Hankel wall failed");
    println!("HAMBURGER_HANKEL_ORACLE_PASS");
}
