// Pure-Rust exact numerical oracle for Wave-18 Batch 1 Suite 3:
// Gelfand-Naimark C*-Algebra Norm Identity, Spectral Radius Formula & Normal Functional Calculus
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

fn matmul<const N: usize>(a: &[[f64; N]; N], b: &[[f64; N]; N]) -> [[f64; N]; N] {
    let mut c = [[0.0_f64; N]; N];
    for i in 0..N {
        for j in 0..N {
            let mut s = 0.0_f64;
            for k in 0..N {
                s += a[i][k] * b[k][j];
            }
            c[i][j] = s;
        }
    }
    c
}

fn transpose<const N: usize>(a: &[[f64; N]; N]) -> [[f64; N]; N] {
    let mut t = [[0.0_f64; N]; N];
    for i in 0..N {
        for j in 0..N {
            t[i][j] = a[j][i];
        }
    }
    t
}

fn sym_max_eig<const N: usize>(m: &[[f64; N]; N]) -> f64 {
    // Jacobi eigensolver on real symmetric N x N matrix -> exact max |lambda|
    let mut a = *m;
    for _ in 0..200 {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0_f64;
        for i in 0..N {
            for j in (i + 1)..N {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-15 { break; }
        let tau = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for r in 0..N {
            if r != p && r != q {
                let arp = a[r][p];
                let arq = a[r][q];
                a[r][p] = c * arp - s * arq;
                a[p][r] = a[r][p];
                a[r][q] = s * arp + c * arq;
                a[q][r] = a[r][q];
            }
        }
    }
    let mut mx = 0.0_f64;
    for i in 0..N {
        if a[i][i].abs() > mx { mx = a[i][i].abs(); }
    }
    mx
}

fn op_norm<const N: usize>(a: &[[f64; N]; N]) -> f64 {
    let ata = matmul(&transpose(a), a);
    sym_max_eig(&ata).sqrt()
}

fn frob_norm<const N: usize>(a: &[[f64; N]; N]) -> f64 {
    let mut s = 0.0_f64;
    for i in 0..N {
        for j in 0..N {
            s += a[i][j] * a[i][j];
        }
    }
    s.sqrt()
}

fn main() {
    // 1. General non-symmetric 4x4 matrix A: C*-identity ||A^* A||_op == ||A||_op^2
    let a = [
        [2.0, -1.0, 0.5, 1.5],
        [0.0, 3.0, -2.0, 0.25],
        [1.0, 0.5, -1.5, 2.0],
        [-0.5, 1.0, 1.0, 2.5],
    ];
    let ata = matmul(&transpose(&a), &a);
    let norm_a = op_norm(&a);
    let norm_ata = op_norm(&ata);
    let cstar_err = (norm_ata - norm_a * norm_a).abs();

    // 2. Normal 4x4 operator N (block skew + symmetric): N^* N == N N^* and ||N||_op == rho(N)
    // Block 1: [[3, -4], [4, 3]] -> eigenvalues 3 +/- 4i, |lambda| = 5
    // Block 2: [[1, -2], [2, 1]] -> eigenvalues 1 +/- 2i, |lambda| = sqrt(5)
    let n_op = [
        [3.0, -4.0, 0.0, 0.0],
        [4.0,  3.0, 0.0, 0.0],
        [0.0,  0.0, 1.0, -2.0],
        [0.0,  0.0, 2.0,  1.0],
    ];
    let ntn = matmul(&transpose(&n_op), &n_op);
    let nnt = matmul(&n_op, &transpose(&n_op));
    let mut normality_err = 0.0_f64;
    for i in 0..4 {
        for j in 0..4 {
            let d = (ntn[i][j] - nnt[i][j]).abs();
            if d > normality_err { normality_err = d; }
        }
    }
    let norm_n = op_norm(&n_op);
    // Gelfand spectral radius limit ||N^k||^{1/k} at k = 8
    let mut npow = n_op;
    for _ in 1..8 {
        npow = matmul(&npow, &n_op);
    }
    let gelfand_k8 = op_norm(&npow).powf(1.0 / 8.0);
    let normal_spectral_err = (norm_n - 5.0).abs();
    let gelfand_normal_err = (gelfand_k8 - 5.0).abs();

    // 3. Honest Failure Wall A: Non-normal nilpotent Jordan block J_4
    // rho(J_4) = 0 (since J_4^4 = 0), yet ||J_4||_op = 1 -> ||J_4||_op - rho(J_4) = 1.0!
    let j4 = [
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
        [0.0, 0.0, 0.0, 0.0],
    ];
    let norm_j4 = op_norm(&j4);
    let j4_2 = matmul(&j4, &j4);
    let j4_4 = matmul(&j4_2, &j4_2);
    let norm_j4_4 = op_norm(&j4_4);
    let jordan_gap = norm_j4 - norm_j4_4.powf(0.25);

    // 4. Honest Failure Wall B: Non-C* Frobenius norm fails ||I_4^* I_4||_F = ||I_4||_F^2
    // ||I_4||_F = 2, ||I_4||_F^2 = 4, yet ||I_4^* I_4||_F = ||I_4||_F = 2 (exact 2x failure!)
    let eye4 = [
        [1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 1.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
    ];
    let frob_i = frob_norm(&eye4);
    let frob_iti = frob_norm(&matmul(&transpose(&eye4), &eye4));
    let frob_cstar_gap = (frob_i * frob_i - frob_iti).abs();

    println!("op_norm_A           = {:.12}", norm_a);
    println!("op_norm_AtA         = {:.12}", norm_ata);
    println!("cstar_identity_err  = {:.3e}", cstar_err);
    println!("normality_err       = {:.3e}", normality_err);
    println!("normal_op_norm      = {:.12} (err = {:.3e})", norm_n, normal_spectral_err);
    println!("gelfand_k8_normal   = {:.12} (err = {:.3e})", gelfand_k8, gelfand_normal_err);
    println!("wall_j4_op_norm     = {:.12}", norm_j4);
    println!("wall_j4_pow4_norm   = {:.3e}", norm_j4_4);
    println!("wall_jordan_gap     = {:.12}", jordan_gap);
    println!("wall_frob_i         = {:.12}", frob_i);
    println!("wall_frob_cstar_gap = {:.12}", frob_cstar_gap);

    assert!(cstar_err < 1e-13, "C*-norm identity failed");
    assert!(normality_err < 1e-15, "Normal operator commutation failed");
    assert!(normal_spectral_err < 1e-14, "Normal spectral radius failed");
    assert!(gelfand_normal_err < 1e-13, "Gelfand k=8 formula failed");
    assert!((jordan_gap - 1.0).abs() < 1e-14, "Wall A: Jordan spectral gap should be 1");
    assert!(norm_j4_4 < 1e-15, "Wall A: J_4^4 must be zero");
    assert!((frob_cstar_gap - 2.0).abs() < 1e-14, "Wall B: Frobenius C*-failure gap should be 2");
    println!("PASS: gelfand_naimark_cstar_oracle");
}
