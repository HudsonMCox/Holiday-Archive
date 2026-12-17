use std::f64::consts::PI;

fn sym_eigs_jacobi(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..2000 {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0_f64;
        for i in 0..n {
            for j in (i + 1)..n {
                let v = a[i][j].abs();
                if v > max_off { max_off = v; p = i; q = j; }
            }
        }
        if max_off < 1e-14 { break; }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 { 1.0 / (tau + (1.0 + tau * tau).sqrt()) } else { -1.0 / (-tau + (1.0 + tau * tau).sqrt()) };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for i in 0..n {
            if i != p && i != q {
                let aip = a[i][p];
                let aiq = a[i][q];
                a[i][p] = c * aip - s * aiq;
                a[p][i] = a[i][p];
                a[i][q] = s * aip + c * aiq;
                a[q][i] = a[i][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

fn build_2magnon_ham(l: usize, j2: f64) -> Vec<Vec<f64>> {
    // Basis: pairs (i, j) with 0 <= i < j < l (dim = L*(L-1)/2 = 15 for L=6)
    // H = sum_r (S_r . S_{r+1} - 1/4) + j2 * sum_r (S_r . S_{r+2} - 1/4)
    let mut pairs = Vec::new();
    let mut idx_map = vec![vec![usize::MAX; l]; l];
    for i in 0..l {
        for j in (i + 1)..l {
            idx_map[i][j] = pairs.len();
            pairs.push((i, j));
        }
    }
    let dim = pairs.len();
    let mut h = vec![vec![0.0; dim]; dim];
    let add_bond = |h: &mut Vec<Vec<f64>>, dist: usize, coup: f64| {
        if coup == 0.0 { return; }
        for (col, &(a, b)) in pairs.iter().enumerate() {
            for r in 0..l {
                let s = (r + dist) % l;
                let has_r = a == r || b == r;
                let has_s = a == s || b == s;
                if has_r != has_s {
                    // Antiparallel spins: diagonal -1/2, off-diagonal flip +1/2
                    h[col][col] -= 0.5 * coup;
                    let na = if a == r { s } else if a == s { r } else { a };
                    let nb = if b == r { s } else if b == s { r } else { b };
                    let (u, v) = if na < nb { (na, nb) } else { (nb, na) };
                    let row = idx_map[u][v];
                    h[row][col] += 0.5 * coup;
                }
            }
        }
    };
    add_bond(&mut h, 1, 1.0);
    add_bond(&mut h, 2, j2);
    h
}

fn main() {
    let l = 6usize;
    let h_xxx = build_2magnon_ham(l, 0.0);
    let eigs_xxx = sym_eigs_jacobi(h_xxx);

    // 1. Exact 2-magnon Bethe Ansatz singlet ground state (P = 0, k2 = -k1):
    // BAE for P = 0: L * k = 2*pi*I + theta(k, -k), with exp(i theta) = -(2 - 2 e^{ik}) / (2 - 2 e^{-ik}) = e^{ik} * (-1)?
    // Exact BAE for P = 0, k1 = k, k2 = -k: cot(k/2) = ... wait:
    // (1 + 1 - 2 e^{ik}) / (1 + 1 - 2 e^{-ik}) = (1 - e^{ik}) / (1 - e^{-ik}) = -e^{ik}
    // So e^{i k L} = -(-e^{ik}) = e^{ik} => e^{i k (L - 1)} = 1 => Wait: for singlet ground state P = 0:
    // Actually S-matrix for XXX is -(1 + e^{i(k1+k2)} - 2 e^{ik1}) / (1 + e^{i(k1+k2)} - 2 e^{ik2}).
    // At k1 + k2 = 0: -(2 - 2 e^{ik}) / (2 - 2 e^{-ik}) = e^{ik} !
    // WAIT: e^{i k L} = e^{ik} => e^{i k (L - 1)} = 1 => k = 2*pi*m / (L - 1) = 2*pi*m / 5!
    // Check m = 2: k = 4*pi/5 => E = 2*(cos(4*pi/5) - 1) = 2*(-(1+sqrt(5))/4 - 1) = -(5 + sqrt(5))/2 = -3.6180339887!
    let k_gs = 4.0 * PI / 5.0;
    let e_bethe_gs = 2.0 * (k_gs.cos() - 1.0);
    let e_exact_gs = eigs_xxx[0];
    let bethe_gs_err = (e_bethe_gs - e_exact_gs).abs();

    // Also m = 1: k = 2*pi/5 => E = 2*(cos(2*pi/5) - 1) = -(5 - sqrt(5))/2 = -1.3819660113!
    let k_ex = 2.0 * PI / 5.0;
    let e_bethe_ex = 2.0 * (k_ex.cos() - 1.0);
    let bethe_ex_err = eigs_xxx.iter().map(|&e| (e - e_bethe_ex).abs()).fold(f64::INFINITY, f64::min);

    // 2. Exact 2-magnon Bethe bound state (complex string at P = pi, k1 = pi/2 + i*alpha, k2 = pi/2 - i*alpha):
    // At P = pi: e^{i(k1+k2)} = -1, so 1 + e^{iP} = 0 => S(k1, k2) = -(-2 e^{ik1})/(-2 e^{ik2}) = -e^{i(k1-k2)} = -e^{-2 alpha}.
    // Wait: at P = pi, E = -1 exactly (since cos(pi/2 + ia) + cos(pi/2 - ia) = 0 => E = -2? Wait: let's check!)
    // At P = pi, E = cos k1 + cos k2 - 2 = 2 cos(P/2) cosh(alpha) - 2 = -2.0! Wait: -2.0 is an exact eigenvalue!
    let e_bethe_bound_pi = -2.0_f64;
    let bound_pi_err = eigs_xxx.iter().map(|&e| (e - e_bethe_bound_pi).abs()).fold(f64::INFINITY, f64::min);

    // 3. Honest Failure Wall: Non-integrable frustrated J1-J2 (Majumdar-Ghosh J2 = 0.5) chain
    let h_mg = build_2magnon_ham(l, 0.5);
    let eigs_mg = sym_eigs_jacobi(h_mg);
    let wall_gs_shift = (eigs_mg[0] - e_bethe_gs).abs();

    println!(
        "BETHE_ANSATZ_ORACLE: e_exact_gs={:.10} e_bethe_gs={:.10} gs_err={:.3e} ex_err={:.3e} bound_pi_err={:.3e} e_mg_gs={:.10} wall_shift={:.6}",
        e_exact_gs, e_bethe_gs, bethe_gs_err, bethe_ex_err, bound_pi_err, eigs_mg[0], wall_gs_shift
    );

    assert!(bethe_gs_err < 1e-13);
    assert!(bethe_ex_err < 1e-13);
    assert!(bound_pi_err < 1e-13);
    assert!(wall_gs_shift > 0.38 && (wall_gs_shift - (3.0 - 5.0_f64.sqrt()) / 2.0).abs() < 1e-13);
    println!("BETHE_ANSATZ_XXZ_SPIN_ORACLE_PASS");
}
