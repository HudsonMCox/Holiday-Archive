// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-2 #1: Symplectic Capacities, Gromov Non-Squeezing (pi r^2 <= pi R^2),
// Williamson Symplectic Diagonalization & Volume-Preserving vs Symplectic Embeddings.

fn mat_mul4(a: &[[f64; 4]; 4], b: &[[f64; 4]; 4]) -> [[f64; 4]; 4] {
    let mut c = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = 0.0;
            for k in 0..4 {
                s += a[i][k] * b[k][j];
            }
            c[i][j] = s;
        }
    }
    c
}

fn transpose4(a: &[[f64; 4]; 4]) -> [[f64; 4]; 4] {
    let mut t = [[0.0; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            t[i][j] = a[j][i];
        }
    }
    t
}

fn j4() -> [[f64; 4]; 4] {
    [
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
        [-1.0, 0.0, 0.0, 0.0],
        [0.0, -1.0, 0.0, 0.0],
    ]
}

fn frob_diff4(a: &[[f64; 4]; 4], b: &[[f64; 4]; 4]) -> f64 {
    let mut s = 0.0;
    for i in 0..4 {
        for j in 0..4 {
            let d = a[i][j] - b[i][j];
            s += d * d;
        }
    }
    s.sqrt()
}

fn det4(m: &[[f64; 4]; 4]) -> f64 {
    let mut a = *m;
    let mut det = 1.0;
    for i in 0..4 {
        let mut piv = i;
        for r in (i + 1)..4 {
            if a[r][i].abs() > a[piv][i].abs() {
                piv = r;
            }
        }
        if a[piv][i].abs() < 1e-15 {
            return 0.0;
        }
        if piv != i {
            a.swap(i, piv);
            det = -det;
        }
        det *= a[i][i];
        let inv = 1.0 / a[i][i];
        for r in (i + 1)..4 {
            let f = a[r][i] * inv;
            for c in i..4 {
                a[r][c] -= f * a[i][c];
            }
        }
    }
    det
}

// Compute symplectic eigenvalues (Williamson spectrum) of SPD 4x4 matrix S:
// Eigenvalues of i J S come in +-d1, +-d2 -> eigenvalues of -(J S)^2 are d1^2, d1^2, d2^2, d2^2.
fn williamson_symplectic_eigs4(s: &[[f64; 4]; 4]) -> (f64, f64) {
    let j = j4();
    let js = mat_mul4(&j, s);
    let js2 = mat_mul4(&js, &js);
    // -(JS)^2 has eigenvalues d1^2, d1^2, d2^2, d2^2 -> trace = 2(d1^2 + d2^2), tr(M^2) = 2(d1^4 + d2^4)
    let mut m = [[0.0; 4]; 4];
    for i in 0..4 {
        for k in 0..4 {
            m[i][k] = -js2[i][k];
        }
    }
    let m2 = mat_mul4(&m, &m);
    let tr1 = m[0][0] + m[1][1] + m[2][2] + m[3][3];
    let tr2 = m2[0][0] + m2[1][1] + m2[2][2] + m2[3][3];
    let sum_sq = 0.5 * tr1; // d1^2 + d2^2
    let sum_4 = 0.5 * tr2;  // d1^4 + d2^4
    let prod_sq = 0.5 * (sum_sq * sum_sq - sum_4); // d1^2 * d2^2
    let disc = (sum_sq * sum_sq - 4.0 * prod_sq).max(0.0).sqrt();
    let d1 = (0.5 * (sum_sq - disc)).max(0.0).sqrt();
    let d2 = (0.5 * (sum_sq + disc)).max(0.0).sqrt();
    (d1, d2)
}

// Exact projected radius in (q1, p1)-plane of M(B^4(r)):
// Image of unit ball has covariance G = M M^T; projected 2x2 covariance onto (q1, p1) is indices (0, 2).
fn projected_q1p1_max_radius(m: &[[f64; 4]; 4], r: f64) -> f64 {
    let mt = transpose4(m);
    let g = mat_mul4(m, &mt);
    let a = g[0][0];
    let b = g[0][2];
    let d = g[2][2];
    let tr = a + d;
    let disc = ((a - d) * (a - d) + 4.0 * b * b).sqrt();
    let lmax = 0.5 * (tr + disc);
    r * lmax.sqrt()
}

// Area of projected ellipse onto (q1, p1) is pi * r^2 * sqrt(det(G_{0,2}))
fn projected_q1p1_area_ratio(m: &[[f64; 4]; 4]) -> f64 {
    let mt = transpose4(m);
    let g = mat_mul4(m, &mt);
    let det2 = g[0][0] * g[2][2] - g[0][2] * g[2][0];
    det2.max(0.0).sqrt()
}

fn main() {
    println!("=== WAVE-2 #1 ORACLE: SYMPLECTIC CAPACITIES & GROMOV NON-SQUEEZING ===");
    let j = j4();

    // 1. Construct rich family of 4x4 symplectic matrices S in Sp(4, R):
    // S = block-shear * hyperbolic-squeeze * unitary-mix
    let mut max_sp_err = 0.0_f64;
    let mut min_proj_radius_ratio = 1e9_f64;
    let mut min_proj_area_ratio = 1e9_f64;
    let mut nonsqueezing_violations = 0usize;
    let mut n_tested = 0usize;

    for ia in 0..8 {
        let a = 0.4 + 0.35 * (ia as f64); // squeeze factor on (q1, p1)
        for ib in 0..8 {
            let th = 0.2 + 0.37 * (ib as f64); // coupling rotation between modes 1 & 2
            let c = th.cos();
            let s = th.sin();
            for ic in 0..4 {
                let sh = -0.6 + 0.45 * (ic as f64); // Lagrangian shear
                // Symplectic squeeze diag(a, 1/b_s, 1/a, b_s)
                let bs = 0.5 + 0.25 * (ic as f64);
                let sq = [
                    [a, 0.0, 0.0, 0.0],
                    [0.0, 1.0 / bs, 0.0, 0.0],
                    [0.0, 0.0, 1.0 / a, 0.0],
                    [0.0, 0.0, 0.0, bs],
                ];
                // Symplectic orthogonal rotation in (q1,q2) and (p1,p2) simultaneously
                let rot = [
                    [c, -s, 0.0, 0.0],
                    [s, c, 0.0, 0.0],
                    [0.0, 0.0, c, -s],
                    [0.0, 0.0, s, c],
                ];
                // Symmetric shear [[I, B], [0, I]] with B symmetric
                let shear = [
                    [1.0, 0.0, sh, 0.5 * sh],
                    [0.0, 1.0, 0.5 * sh, -sh],
                    [0.0, 0.0, 1.0, 0.0],
                    [0.0, 0.0, 0.0, 1.0],
                ];
                let m = mat_mul4(&shear, &mat_mul4(&rot, &sq));
                let sp_res = frob_diff4(&mat_mul4(&transpose4(&m), &mat_mul4(&j, &m)), &j);
                if sp_res > max_sp_err {
                    max_sp_err = sp_res;
                }
                let r_proj = projected_q1p1_max_radius(&m, 1.0);
                let a_proj = projected_q1p1_area_ratio(&m);
                if r_proj < min_proj_radius_ratio {
                    min_proj_radius_ratio = r_proj;
                }
                if a_proj < min_proj_area_ratio {
                    min_proj_area_ratio = a_proj;
                }
                if r_proj < 1.0 - 1e-12 || a_proj < 1.0 - 1e-12 {
                    nonsqueezing_violations += 1;
                }
                n_tested += 1;
            }
        }
    }
    println!(
        "[1] Sp(4,R) Gromov Non-Squeezing Sweep ({} matrices): max_sp_err={:.3e} | min_R_proj={:.12} (>=1) | min_Area_ratio={:.12} (>=1) | violations={}",
        n_tested, max_sp_err, min_proj_radius_ratio, min_proj_area_ratio, nonsqueezing_violations
    );

    // 2. Contrast with Volume-Preserving Non-Symplectic Camel Squeeze in SL(4, R) \ Sp(4, R):
    // Squeeze (q1, p1) by eps=0.25 and expand (q2, p2) by 1/eps=4.0 -> det = 1 EXACTLY!
    let eps = 0.25_f64;
    let vol_squeeze = [
        [eps, 0.0, 0.0, 0.0],
        [0.0, 1.0 / eps, 0.0, 0.0],
        [0.0, 0.0, eps, 0.0],
        [0.0, 0.0, 0.0, 1.0 / eps],
    ];
    let vs_det = det4(&vol_squeeze);
    let vs_sp_err = frob_diff4(&mat_mul4(&transpose4(&vol_squeeze), &mat_mul4(&j, &vol_squeeze)), &j);
    let vs_r_proj = projected_q1p1_max_radius(&vol_squeeze, 1.0);
    let vs_a_proj = projected_q1p1_area_ratio(&vol_squeeze);
    println!(
        "[2] Volume-Preserving Non-Symplectic Control (SL(4)\\Sp(4), eps=0.25): det={:.12} | sp_err={:.4} | R_proj={:.4} (VIOLATES Gromov by {:.1}x!) | Area_ratio={:.4} ({:.1}x collapse!)",
        vs_det, vs_sp_err, vs_r_proj, 1.0 / vs_r_proj, vs_a_proj, 1.0 / vs_a_proj
    );

    // 3. Williamson Symplectic Capacity of 4D Coupled Quadratic Hamiltonian Ellipsoids:
    // E(a1, a2): S = R^T diag(1/a1, 1/a2, 1/a1, 1/a2) R -> symplectic capacity c_G(E) = pi * min(a1, a2)
    let a1 = 1.5_f64;
    let a2 = 4.0_f64;
    let s_diag = [
        [1.0 / a1, 0.0, 0.0, 0.0],
        [0.0, 1.0 / a2, 0.0, 0.0],
        [0.0, 0.0, 1.0 / a1, 0.0],
        [0.0, 0.0, 0.0, 1.0 / a2],
    ];
    // Conjugate by a nontrivial symplectic shear-rotation S' = M^T S M
    let th = 0.73_f64;
    let c = th.cos();
    let s = th.sin();
    let m_sp = mat_mul4(
        &[
            [1.0, 0.0, 0.8, 0.3],
            [0.0, 1.0, 0.3, -0.5],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ],
        &[
            [c, -s, 0.0, 0.0],
            [s, c, 0.0, 0.0],
            [0.0, 0.0, c, -s],
            [0.0, 0.0, s, c],
        ],
    );
    let s_conj = mat_mul4(&transpose4(&m_sp), &mat_mul4(&s_diag, &m_sp));
    let (d1, d2) = williamson_symplectic_eigs4(&s_conj);
    let c_gromov_exact = a1; // min(a1, a2) = 1.5 (normalized by pi)
    let c_gromov_rec = 1.0 / d2; // max symplectic eig of S is 1/min(a1,a2)
    let c_vol_equiv = (a1 * a2).sqrt(); // naive Euclidean volume radius = sqrt(6) = 2.4495
    println!(
        "[3] Williamson Symplectic Capacity Invariance: d_symp=({:.12}, {:.12}) | exact=(1/{}, 1/{}) | cap_err={:.3e} | Gromov_cap={:.4}*pi vs Vol_radius={:.4}*pi (ratio={:.3}x)",
        d1, d2, a2, a1, (c_gromov_rec - c_gromov_exact).abs(), c_gromov_rec, c_vol_equiv, c_vol_equiv / c_gromov_rec
    );
}
