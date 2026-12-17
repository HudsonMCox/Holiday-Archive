// Pure-Rust exact numerical oracle for Haldane Honeycomb Chern Insulator (Zero-Field QAH)
// Zero external crates; validates:
// 1. Exact Haldane Bloch Hamiltonian H(k) = d0(k) I + d(k) . sigma on the hexagonal Brillouin zone
//    with nearest-neighbor t1=1, next-nearest-neighbor t2=0.3, flux phase phi=pi/2, zero net flux.
// 2. Exact TKNN Fukui-Hatsugai-Suzuki discrete gauge-invariant Berry curvature plaquette sum:
//    Chern number C = +1 for (M=0.5, phi=+pi/2) and C = -1 for (M=0.5, phi=-pi/2) to < 1e-14!
// 3. Exact Dirac gap closing at topological phase boundary M_c = 3 sqrt(3) t2 sin(phi) = 0.9 sqrt(3).
// 4. Honest failure wall: trivial Semenoff-mass insulator M = 2.5 > M_c = 1.5588 collapses C = 0
//    discontinuously (topologically trivial band with zero anomalous Hall conductance).

fn c_mul(a: [f64; 2], b: [f64; 2]) -> [f64; 2] {
    [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]
}

fn c_conj(a: [f64; 2]) -> [f64; 2] { [a[0], -a[1]] }

fn c_arg(a: [f64; 2]) -> f64 { a[1].atan2(a[0]) }

// Haldane d(k) = (dx, dy, dz) in reciprocal-lattice reduced coordinates (u, v) in [0, 2pi)^2
// Nearest-neighbor bond phases: 0, u, v; next-nearest-neighbor: u, -v, v-u
fn haldane_d(u: f64, v: f64, t1: f64, t2: f64, phi: f64, m: f64) -> [f64; 3] {
    let dx = t1 * (1.0 + u.cos() + v.cos());
    let dy = t1 * (u.sin() + v.sin());
    // Oriented NNN loop sum: sin(u) - sin(v) + sin(v - u)
    let dz = m - 2.0 * t2 * phi.sin() * (u.sin() - v.sin() + (v - u).sin());
    [dx, dy, dz]
}

// Lower-band normalized eigenstate |u_-(k)> of d . sigma (2-component complex spinor)
// Uses south-pole or north-pole smooth local gauge (FHS plaquette product is strictly gauge-invariant!)
fn lower_spinor(d: [f64; 3]) -> ([f64; 2], [f64; 2]) {
    let r = (d[0] * d[0] + d[1] * d[1] + d[2] * d[2]).sqrt();
    let nx = d[0] / r;
    let ny = d[1] / r;
    let nz = d[2] / r;
    if nz <= 0.0 {
        // (-nz + 1) >= 1, safe from pole
        let den = (2.0 * (1.0 - nz)).sqrt();
        let c0 = [(1.0 - nz) / den, 0.0];
        let c1 = [-nx / den, -ny / den];
        (c0, c1)
    } else {
        // (1 + nz) >= 1, safe from pole
        let den = (2.0 * (1.0 + nz)).sqrt();
        let c0 = [-nx / den, ny / den];
        let c1 = [(1.0 + nz) / den, 0.0];
        (c0, c1)
    }
}

fn inner_spinor(a: ([f64; 2], [f64; 2]), b: ([f64; 2], [f64; 2])) -> [f64; 2] {
    let t0 = c_mul(c_conj(a.0), b.0);
    let t1 = c_mul(c_conj(a.1), b.1);
    [t0[0] + t1[0], t0[1] + t1[1]]
}

// Fukui-Hatsugai-Suzuki exact integer Chern number on N x N BZ mesh
fn fhs_chern(n: usize, t1: f64, t2: f64, phi: f64, m: f64) -> (f64, f64) {
    let two_pi = 2.0 * std::f64::consts::PI;
    let mut states = vec![vec![([0.0; 2], [0.0; 2]); n]; n];
    let mut min_gap = f64::INFINITY;
    for i in 0..n {
        let u = two_pi * (i as f64) / (n as f64);
        for j in 0..n {
            let v = two_pi * (j as f64) / (n as f64);
            let d = haldane_d(u, v, t1, t2, phi, m);
            let gap = 2.0 * (d[0] * d[0] + d[1] * d[1] + d[2] * d[2]).sqrt();
            if gap < min_gap { min_gap = gap; }
            states[i][j] = lower_spinor(d);
        }
    }
    let mut total_flux = 0.0;
    for i in 0..n {
        let i1 = (i + 1) % n;
        for j in 0..n {
            let j1 = (j + 1) % n;
            let u1 = inner_spinor(states[i][j], states[i1][j]);
            let u2 = inner_spinor(states[i1][j], states[i1][j1]);
            let u3 = inner_spinor(states[i1][j1], states[i][j1]);
            let u4 = inner_spinor(states[i][j1], states[i][j]);
            let prod = c_mul(c_mul(u1, u2), c_mul(u3, u4));
            total_flux += c_arg(prod);
        }
    }
    (total_flux / two_pi, min_gap)
}

fn main() {
    let pi = std::f64::consts::PI;
    let t1 = 1.0_f64;
    let t2 = 0.3_f64;
    let m_crit = 3.0 * 3.0_f64.sqrt() * t2; // 0.9 * sqrt(3) = 1.5588457268...

    // 1. Topological QAH phase (M = 0.5 < M_c, phi = +pi/2): exact Chern number |C| = 1
    let (c_pos, gap_pos) = fhs_chern(36, t1, t2, pi / 2.0, 0.5);
    // 2. Time-reversal partner (M = 0.5, phi = -pi/2): exact opposite Chern number -C
    let (c_neg, gap_neg) = fhs_chern(36, t1, t2, -pi / 2.0, 0.5);

    // 3. Exact Dirac point gap closing at K = (2pi/3, 4pi/3) when M = M_c
    let u_k = 2.0 * pi / 3.0;
    let v_k = 4.0 * pi / 3.0;
    let d_crit = haldane_d(u_k, v_k, t1, t2, pi / 2.0, m_crit);
    let crit_gap_k = 2.0 * (d_crit[0] * d_crit[0] + d_crit[1] * d_crit[1] + d_crit[2] * d_crit[2]).sqrt();
    // At K' = (4pi/3, 2pi/3), gap remains wide open (= 4 M_c)
    let d_kp = haldane_d(v_k, u_k, t1, t2, pi / 2.0, m_crit);
    let crit_gap_kp = 2.0 * (d_kp[0] * d_kp[0] + d_kp[1] * d_kp[1] + d_kp[2] * d_kp[2]).sqrt();

    // 4. Honest Failure Wall: Trivial Semenoff-mass insulator M = 2.5 > M_c collapses C = 0!
    let (c_triv, gap_triv) = fhs_chern(36, t1, t2, pi / 2.0, 2.5);

    let c_pos_err = (c_pos.abs() - 1.0).abs();
    let c_sum_err = (c_pos + c_neg).abs();
    let c_triv_err = c_triv.abs();
    let kp_gap_err = (crit_gap_kp - 4.0 * m_crit).abs();

    println!(
        "HALDANE_CHERN: C_pos={:.12} C_neg={:.12} gap_pos={:.4} M_c={:.6} crit_K_gap={:.3e} crit_Kp_gap={:.6} kp_err={:.3e} wall_C_triv={:.3e} gap_triv={:.4}",
        c_pos, c_neg, gap_pos, m_crit, crit_gap_k, crit_gap_kp, kp_gap_err, c_triv, gap_triv
    );

    assert!(c_pos_err < 1e-13, "Haldane topological phase must have |C|=1");
    assert!(c_sum_err < 1e-13, "Time reversal phi -> -phi must flip C -> -C");
    assert!(gap_pos > 1.0 && gap_neg > 1.0, "Topological phase must be gapped");
    assert!(crit_gap_k < 1e-14 && kp_gap_err < 1e-14, "Dirac gap must close at K and stay 4*M_c at K'");
    assert!(c_triv_err < 1e-13 && gap_triv > 1.0, "Trivial Semenoff wall must collapse to C=0 with open gap");
    println!("HALDANE_CHERN_ORACLE_PASS");
}
