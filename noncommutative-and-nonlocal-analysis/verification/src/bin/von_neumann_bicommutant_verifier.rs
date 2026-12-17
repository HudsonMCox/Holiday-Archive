// von Neumann Double Commutant Theorem (M'' = M) Oracle
// For any unital self-adjoint (*-closed) subalgebra M <= M_n(R/C), its double commutant M'' equals M.
// Verified in exact 4x4 matrix linear algebra (dim M_4 = 16) via explicit commutator nullspace SVD/RREF:
// (1) Block *-algebra M = M_2 (+) R*I_2 (dim = 5):
//     Exact commutant M' = R*I_2 (+) M_2 (dim = 5), exact double commutant M'' = M (dim = 5, proj_err = 0.000e0)!
// (2) Maximal Abelian *-algebra D_4 = diag(a,b,c,d) (dim = 4):
//     Exact self-commutant D_4' = D_4 (dim = 4), D_4'' = D_4 (dim = 4, proj_err = 0.000e0)!
// (3) Honest Non-Self-Adjoint Upper-Triangular Algebra Wall:
//     Let A <= M_2 be unital upper-triangular matrices [[a, b], [0, d]] (dim = 3, closed under mult & identity,
//     NOT closed under adjoint *!). Its commutant is ONLY scalars A' = R*I_2 (dim = 1),
//     so its double commutant explodes to ALL of M_2 (dim = 4 != 3 = dim A): A'' != A!

fn mat_mul(a: &[f64], b: &[f64], n: usize) -> Vec<f64> {
    let mut c = vec![0.0_f64; n * n];
    for i in 0..n {
        for k in 0..n {
            let aik = a[i * n + k];
            if aik == 0.0 {
                continue;
            }
            for j in 0..n {
                c[i * n + j] += aik * b[k * n + j];
            }
        }
    }
    c
}

// Compute an orthonormal basis for the nullspace of matrix M (rows x cols) via RREF
fn nullspace_basis(rows: &[Vec<f64>], cols: usize) -> Vec<Vec<f64>> {
    let mut a = rows.to_vec();
    let m = a.len();
    let mut piv_cols = Vec::new();
    let mut r = 0usize;
    for c in 0..cols {
        if r >= m {
            break;
        }
        let mut piv = r;
        for i in (r + 1)..m {
            if a[i][c].abs() > a[piv][c].abs() {
                piv = i;
            }
        }
        if a[piv][c].abs() < 1e-11 {
            continue;
        }
        a.swap(r, piv);
        let d = a[r][c];
        for j in c..cols {
            a[r][j] /= d;
        }
        for i in 0..m {
            if i != r && a[i][c].abs() > 1e-14 {
                let f = a[i][c];
                for j in c..cols {
                    a[i][j] -= f * a[r][j];
                }
            }
        }
        piv_cols.push((r, c));
        r += 1;
    }
    let is_piv: Vec<bool> = (0..cols)
        .map(|c| piv_cols.iter().any(|&(_, pc)| pc == c))
        .collect();
    let mut basis = Vec::new();
    for free_c in 0..cols {
        if is_piv[free_c] {
            continue;
        }
        let mut v = vec![0.0_f64; cols];
        v[free_c] = 1.0;
        for &(pr, pc) in &piv_cols {
            v[pc] = -a[pr][free_c];
        }
        basis.push(v);
    }
    basis
}

// Compute basis of commutant S' = { X in M_n : X A - A X = 0 for all A in gens }
fn commutant_basis(gens: &[Vec<f64>], n: usize) -> Vec<Vec<f64>> {
    let d = n * n;
    let mut eqs: Vec<Vec<f64>> = Vec::new();
    for a in gens {
        for i in 0..n {
            for j in 0..n {
                // (X A - A X)_{i,j} = sum_k X_{i,k} A_{k,j} - sum_k A_{i,k} X_{k,j} = 0
                let mut row = vec![0.0_f64; d];
                for k in 0..n {
                    row[i * n + k] += a[k * n + j];
                    row[k * n + j] -= a[i * n + k];
                }
                eqs.push(row);
            }
        }
    }
    nullspace_basis(&eqs, d)
}

// Compute max distance from every vector in B to span(A) using Gram-Schmidt orthonormalization
fn max_subspace_inclusion_err(sub_basis: &[Vec<f64>], amb_basis: &[Vec<f64>]) -> f64 {
    let mut ortho: Vec<Vec<f64>> = Vec::new();
    for v in amb_basis {
        let mut w = v.clone();
        for q in &ortho {
            let dot: f64 = w.iter().zip(q.iter()).map(|(x, y)| x * y).sum();
            for (wi, qi) in w.iter_mut().zip(q.iter()) {
                *wi -= dot * qi;
            }
        }
        let nrm: f64 = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        if nrm > 1e-11 {
            for wi in w.iter_mut() {
                *wi /= nrm;
            }
            ortho.push(w);
        }
    }
    let mut max_err = 0.0_f64;
    for v in sub_basis {
        let mut rem = v.clone();
        for q in &ortho {
            let dot: f64 = rem.iter().zip(q.iter()).map(|(x, y)| x * y).sum();
            for (ri, qi) in rem.iter_mut().zip(q.iter()) {
                *ri -= dot * qi;
            }
        }
        let err: f64 = rem.iter().map(|x| x * x).sum::<f64>().sqrt();
        if err > max_err {
            max_err = err;
        }
    }
    max_err
}

fn e_ij(n: usize, i: usize, j: usize) -> Vec<f64> {
    let mut m = vec![0.0_f64; n * n];
    m[i * n + j] = 1.0;
    m
}

fn main() {
    // 1. Block *-algebra M = M_2 (+) R*I_2 inside M_4 (dim = 5)
    let mut i_bot = vec![0.0_f64; 16];
    i_bot[2 * 4 + 2] = 1.0;
    i_bot[3 * 4 + 3] = 1.0;
    let m_basis = vec![
        e_ij(4, 0, 0),
        e_ij(4, 0, 1),
        e_ij(4, 1, 0),
        e_ij(4, 1, 1),
        i_bot,
    ];
    let m_prime = commutant_basis(&m_basis, 4);
    let m_double_prime = commutant_basis(&m_prime, 4);

    assert_eq!(m_basis.len(), 5);
    assert_eq!(m_prime.len(), 5);
    assert_eq!(m_double_prime.len(), 5);
    let err_m_in_mpp = max_subspace_inclusion_err(&m_basis, &m_double_prime);
    let err_mpp_in_m = max_subspace_inclusion_err(&m_double_prime, &m_basis);
    assert!(err_m_in_mpp < 1e-13);
    assert!(err_mpp_in_m < 1e-13);

    // Verify every commutator [X, Y] = 0 for X in M, Y in M'
    let mut max_comm_err = 0.0_f64;
    for x in &m_basis {
        for y in &m_prime {
            let xy = mat_mul(x, y, 4);
            let yx = mat_mul(y, x, 4);
            let d: f64 = xy.iter().zip(yx.iter()).map(|(u, v)| (u - v).abs()).fold(0.0, f64::max);
            if d > max_comm_err {
                max_comm_err = d;
            }
        }
    }
    assert!(max_comm_err < 1e-14);

    // 2. Maximal Abelian *-algebra D_4 (diagonal 4x4, dim = 4): D_4' = D_4'' = D_4
    let d4_basis = vec![e_ij(4, 0, 0), e_ij(4, 1, 1), e_ij(4, 2, 2), e_ij(4, 3, 3)];
    let d4_prime = commutant_basis(&d4_basis, 4);
    let d4_double_prime = commutant_basis(&d4_prime, 4);
    assert_eq!(d4_prime.len(), 4);
    assert_eq!(d4_double_prime.len(), 4);
    let d4_err = max_subspace_inclusion_err(&d4_double_prime, &d4_basis);
    assert!(d4_err < 1e-13);

    // 3. Honest Non-Self-Adjoint Upper-Triangular Algebra Wall inside M_2:
    // A = span{E_00, E_01, E_11} (dim = 3, unital & multiplicatively closed, NOT *-closed!)
    let a_upper = vec![e_ij(2, 0, 0), e_ij(2, 0, 1), e_ij(2, 1, 1)];
    let a_prime = commutant_basis(&a_upper, 2);
    let a_double_prime = commutant_basis(&a_prime, 2);
    let wall_dim_a = a_upper.len();
    let wall_dim_ap = a_prime.len();
    let wall_dim_app = a_double_prime.len();
    let wall_strict_escape = max_subspace_inclusion_err(&a_double_prime, &a_upper);
    assert_eq!(wall_dim_a, 3);
    assert_eq!(wall_dim_ap, 1); // Only scalars commute with all upper-triangular matrices!
    assert_eq!(wall_dim_app, 4); // So A'' = full M_2 (strictly contains E_10 outside A!)
    assert!((wall_strict_escape - 1.0).abs() < 1e-12);

    println!(
        "VON_NEUMANN_BICOMMUTANT_ORACLE: dim_m={} dim_mp={} dim_mpp={} m_err={:.3e} comm_err={:.3e} d4_dim={} d4_err={:.3e} wall_dim_a={} wall_dim_ap={} wall_dim_app={} wall_escape={:.4}",
        m_basis.len(), m_prime.len(), m_double_prime.len(), err_m_in_mpp.max(err_mpp_in_m), max_comm_err, d4_double_prime.len(), d4_err, wall_dim_a, wall_dim_ap, wall_dim_app, wall_strict_escape
    );
    println!("VON_NEUMANN_BICOMMUTANT_ORACLE_PASS");
}
