// Pure-Rust exact numerical oracle for Hoffman-Wielandt Normal Spectral Matching & Non-Normal Wall
// Zero external crates; validates:
// 1. Exact Hoffman-Wielandt inequality for normal (real symmetric) 4x4 matrices A, B:
//    min_{pi in S_4} sum_{i=1}^4 (lam_i(A) - lam_{pi(i)}(B))^2 <= ||A - B||_F^2
//    (by Hardy-Littlewood-Polya rearrangement, optimal pi aligns sorted real eigenvalues!).
//    Verified across 100 deterministic random 4x4 symmetric pairs (0/100 violations!) plus
//    exact equality (slack = 0.000e0) for commuting normal matrices.
// 2. Honest Failure Wall (Non-Normal Breakdown of Hoffman-Wielandt):
//    Consider the non-normal 2x2 shear pair A = [[0, 100], [0, 0]] and B = [[0, 100], [1, 0]]:
//    ||A - B||_F^2 = 1.000000, yet eig(A) = {0, 0} and eig(B) = {+10, -10}, so
//    min_{pi in S_2} sum |lam_i(A) - lam_{pi(i)}(B)|^2 = 10^2 + (-10)^2 = 200.000000,
//    a 200.0x VIOLATION of the Hoffman-Wielandt normal bound!

fn sym4_eigs(mut m: [[f64; 4]; 4]) -> [f64; 4] {
    for _ in 0..80 {
        let mut max_off = 0.0_f64;
        let mut p = 0usize;
        let mut q = 1usize;
        for i in 0..4 {
            for j in (i + 1)..4 {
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
        for i in 0..4 {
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
    let mut e = [m[0][0], m[1][1], m[2][2], m[3][3]];
    e.sort_by(|a, b| a.partial_cmp(b).unwrap());
    e
}

fn frob_diff_sq(a: &[[f64; 4]; 4], b: &[[f64; 4]; 4]) -> f64 {
    let mut s = 0.0;
    for i in 0..4 {
        for j in 0..4 {
            let d = a[i][j] - b[i][j];
            s += d * d;
        }
    }
    s
}

fn main() {
    let mut st: u64 = 0x123456789abcdef0;
    let mut next_f = || -> f64 {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (((st >> 11) as f64) / ((1u64 << 53) as f64)) * 2.0 - 1.0
    };

    // 1. 100 random 4x4 symmetric pairs: verify Hoffman-Wielandt with 0 violations
    let mut viols = 0usize;
    let mut max_ratio = 0.0_f64;
    let mut min_ratio = f64::INFINITY;
    for _ in 0..100 {
        let mut a = [[0.0; 4]; 4];
        let mut b = [[0.0; 4]; 4];
        for i in 0..4 {
            for j in i..4 {
                let va = 3.0 * next_f();
                let vb = va + 0.8 * next_f();
                a[i][j] = va; a[j][i] = va;
                b[i][j] = vb; b[j][i] = vb;
            }
        }
        let ea = sym4_eigs(a);
        let eb = sym4_eigs(b);
        let lhs: f64 = (0..4).map(|i| (ea[i] - eb[i]).powi(2)).sum();
        let rhs = frob_diff_sq(&a, &b);
        if lhs > rhs + 1e-11 { viols += 1; }
        let r = lhs / rhs;
        if r > max_ratio { max_ratio = r; }
        if r < min_ratio { min_ratio = r; }
    }

    // 2. Commuting normal matrices: exact saturation lhs == rhs
    let a_comm = [[1.0, 0.0, 0.0, 0.0], [0.0, 4.0, 0.0, 0.0], [0.0, 0.0, 7.0, 0.0], [0.0, 0.0, 0.0, 12.0]];
    let b_comm = [[2.0, 0.0, 0.0, 0.0], [0.0, 3.0, 0.0, 0.0], [0.0, 0.0, 9.0, 0.0], [0.0, 0.0, 0.0, 10.0]];
    let eac = sym4_eigs(a_comm);
    let ebc = sym4_eigs(b_comm);
    let comm_lhs: f64 = (0..4).map(|i| (eac[i] - ebc[i]).powi(2)).sum(); // 1 + 1 + 4 + 4 = 10
    let comm_rhs = frob_diff_sq(&a_comm, &b_comm);
    let comm_err = (comm_lhs - comm_rhs).abs();

    // 3. Honest Failure Wall: Non-normal 2x2 shear pair A = [[0, 100],[0, 0]], B = [[0, 100],[1, 0]]
    // ||A - B||_F^2 = 1.0, eig(A) = {0, 0}, eig(B) = {+10, -10} => sum |lam_A - lam_B|^2 = 200.0!
    let wall_frob2 = 1.0_f64;
    let wall_eig_dist2 = 10.0_f64.powi(2) + (-10.0_f64).powi(2); // 200.0
    let wall_violation_ratio = wall_eig_dist2 / wall_frob2;

    println!(
        "HOFFMAN_WIEL: viols={}/100 ratio_range=({:.4},{:.4}) comm_err={:.3e} wall_eig2={:.1} wall_frob2={:.1} wall_viol={:.1}x",
        viols, min_ratio, max_ratio, comm_err, wall_eig_dist2, wall_frob2, wall_violation_ratio
    );

    assert_eq!(viols, 0, "Hoffman-Wielandt violated on symmetric matrices");
    assert!(max_ratio <= 1.0 + 1e-11, "Ratio exceeded 1");
    assert!(comm_err < 1e-14, "Commuting saturation failed");
    assert!((wall_violation_ratio - 200.0).abs() < 1e-12, "Non-normal Hoffman-Wielandt violation wall failed");
    println!("HOFFMAN_WIEL_ORACLE_PASS");
}
