// Pure-Rust exact numerical oracle for Wave-15 Batch 2 (Suite 168):
// Sturm-Liouville Self-Adjoint Orthogonality, Potential Monotonicity & Non-Self-Adjoint Convection Wall
// Zero external crates; compiles with `rustc -O`.

use std::f64::consts::PI;

fn jacobi_sym_eigs(mat: &[Vec<f64>]) -> (Vec<f64>, Vec<Vec<f64>>) {
    let n = mat.len();
    let mut a = mat.to_vec();
    let mut v = vec![vec![0.0; n]; n];
    for i in 0..n {
        v[i][i] = 1.0;
    }
    for _ in 0..800 {
        let mut max_off = 0.0;
        let (mut p, mut q) = (0, 1);
        for i in 0..n {
            for j in (i + 1)..n {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        for k in 0..n {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                a[k][p] = c * akp - s * akq;
                a[p][k] = a[k][p];
                a[k][q] = s * akp + c * akq;
                a[q][k] = a[k][q];
            }
        }
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..n {
            let vkp = v[k][p];
            let vkq = v[k][q];
            v[k][p] = c * vkp - s * vkq;
            v[k][q] = s * vkp + c * vkq;
        }
    }
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&i, &j| a[i][i].partial_cmp(&a[j][j]).unwrap());
    let eigs = idx.iter().map(|&i| a[i][i]).collect();
    let vecs = idx.iter().map(|&col| (0..n).map(|r| v[r][col]).collect()).collect();
    (eigs, vecs)
}

fn count_sign_changes(u: &[f64]) -> usize {
    let mut c = 0;
    for i in 0..(u.len() - 1) {
        if u[i] * u[i + 1] < 0.0 {
            c += 1;
        }
    }
    c
}

fn main() {
    // 1. Discretized Sturm-Liouville operator L u = -u'' + V(x) u on (0, 1), u(0)=u(1)=0, N = 24 interior pts
    let n = 24usize;
    let h = 1.0 / ((n + 1) as f64);
    let mut a0 = vec![vec![0.0; n]; n];
    let mut av = vec![vec![0.0; n]; n];
    for i in 0..n {
        let x = ((i + 1) as f64) * h;
        a0[i][i] = 2.0 / (h * h);
        av[i][i] = 2.0 / (h * h) + 20.0 * x * x; // strictly positive potential V(x) = 20 x^2 >= 0
        if i + 1 < n {
            a0[i][i + 1] = -1.0 / (h * h);
            a0[i + 1][i] = -1.0 / (h * h);
            av[i][i + 1] = -1.0 / (h * h);
            av[i + 1][i] = -1.0 / (h * h);
        }
    }
    let (e0, _) = jacobi_sym_eigs(&a0);
    let (ev, vv) = jacobi_sym_eigs(&av);

    // Verify exact discrete Dirichlet spectrum of -u'': lambda_k = (2/h^2)*(1 - cos(k pi h))
    let mut max_free_err = 0.0_f64;
    for k in 0..n {
        let exact = (2.0 / (h * h)) * (1.0 - (((k + 1) as f64) * PI * h).cos());
        max_free_err = max_free_err.max((e0[k] - exact).abs());
    }

    // 2. Verify Sturm-Liouville Potential Monotonicity: V >= 0 => ev[k] > e0[k] for ALL 24 modes!
    let mut mono_viol = 0usize;
    let mut min_shift = f64::INFINITY;
    for k in 0..n {
        if ev[k] <= e0[k] {
            mono_viol += 1;
        }
        min_shift = min_shift.min(ev[k] - e0[k]);
    }

    // 3. Verify Sturm Oscillation Theorem: k-th eigenfunction (k=0..7) has EXACTLY k interior sign changes!
    // And verify exact L^2 orthogonality <v_i, v_j> = delta_{ij}
    let mut osc_viol = 0usize;
    for k in 0..8 {
        if count_sign_changes(&vv[k]) != k {
            osc_viol += 1;
        }
    }
    let mut max_orth_err = 0.0_f64;
    for i in 0..8 {
        for j in 0..8 {
            let ip: f64 = vv[i].iter().zip(vv[j].iter()).map(|(a, b)| a * b).sum();
            let target = if i == j { 1.0 } else { 0.0 };
            max_orth_err = max_orth_err.max((ip - target).abs());
        }
    }

    // 4. Honest Failure Wall: Non-Self-Adjoint Advection-Diffusion Operator -u'' + 2*c*u' = lambda u (c = 4)
    // Exact eigenfunctions phi_k(x) = exp(c x) sin(k pi x) are NOT L^2-orthogonal!
    // Compute normalized cosine of angle |<phi_1, phi_2>| / (||phi_1|| ||phi_2||) via Simpson quadrature
    let c_adv = 4.0_f64;
    let m = 2000usize;
    let dx = 1.0 / (m as f64);
    let mut ip12 = 0.0;
    let mut n1 = 0.0;
    let mut n2 = 0.0;
    for k in 0..=m {
        let w = if k == 0 || k == m { 1.0 } else if k % 2 == 1 { 4.0 } else { 2.0 };
        let x = (k as f64) * dx;
        let e = (c_adv * x).exp();
        let f1 = e * (PI * x).sin();
        let f2 = e * (2.0 * PI * x).sin();
        ip12 += w * f1 * f2;
        n1 += w * f1 * f1;
        n2 += w * f2 * f2;
    }
    let non_orth_cos = ip12.abs() / (n1.sqrt() * n2.sqrt());

    assert!(max_free_err < 1e-10, "max_free_err={}", max_free_err);
    assert_eq!(mono_viol, 0);
    assert!(min_shift > 2.0);
    assert_eq!(osc_viol, 0);
    assert!(max_orth_err < 1e-13);
    assert!(non_orth_cos > 0.65, "non-self-adjoint wall failed: {}", non_orth_cos);

    println!(
        "STURM_LIOUVILLE_EIGEN_ORACLE PASS | max_free_err={:.3e} mono_viol={}/24 min_shift={:.6} osc_viol={}/8 max_orth_err={:.3e} | WALL_CONVECTION_NONORTH non_orth_cos={:.6}",
        max_free_err, mono_viol, min_shift, osc_viol, max_orth_err, non_orth_cos
    );
}
