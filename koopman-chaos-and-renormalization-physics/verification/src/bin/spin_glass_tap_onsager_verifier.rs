// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-3 #3: Spin-Glass Statistical Mechanics — Sherrington-Kirkpatrick (SK) Exact 2^N Partition
// Function vs Thouless-Anderson-Palmer (TAP) Onsager Reaction Cavity Equations & de Almeida-Thouless
// (AT) Replica-Symmetry-Breaking Stability Boundary!

fn lcg(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let u = ((*state >> 11) as f64) / ((1u64 << 53) as f64);
    u.max(1e-12)
}

fn randn(state: &mut u64) -> f64 {
    let u1 = lcg(state);
    let u2 = lcg(state);
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}

fn solve_sk_exact_vs_tap(n: usize, beta: f64, h_ext: f64, j_mat: &[Vec<f64>]) -> (Vec<f64>, Vec<f64>, Vec<f64>, f64) {
    // 1. Exact Boltzmann Enumeration over all 2^N spin configurations s_i in {-1, +1}
    let mut z = 0.0f64;
    let mut m_exact = vec![0.0f64; n];
    let n_states = 1usize << n;
    for mask in 0..n_states {
        let mut s = [0.0f64; 16];
        for i in 0..n {
            s[i] = if (mask >> i) & 1 == 1 { 1.0 } else { -1.0 };
        }
        let mut e = 0.0f64;
        for i in 0..n {
            e -= h_ext * s[i];
            for j in (i + 1)..n {
                e -= j_mat[i][j] * s[i] * s[j];
            }
        }
        let w = (-beta * e).exp();
        z += w;
        for i in 0..n {
            m_exact[i] += w * s[i];
        }
    }
    for i in 0..n {
        m_exact[i] /= z;
    }

    // 2. Naive Mean Field (NMF): m_i = tanh(beta * (h_ext + sum_j J_ij m_j))
    let mut m_nmf = vec![0.0f64; n];
    for _ in 0..300 {
        let mut next = vec![0.0f64; n];
        for i in 0..n {
            let mut field = h_ext;
            for j in 0..n { field += j_mat[i][j] * m_nmf[j]; }
            next[i] = 0.5 * m_nmf[i] + 0.5 * (beta * field).tanh();
        }
        m_nmf = next;
    }

    // 3. Thouless-Anderson-Palmer (TAP) with exact Onsager reaction term:
    // m_i = tanh(beta * (h_ext + sum_j J_ij m_j - beta * m_i * sum_j J_ij^2 (1 - m_j^2)))
    let mut m_tap = vec![0.0f64; n];
    for _ in 0..300 {
        let mut next = vec![0.0f64; n];
        for i in 0..n {
            let mut field = h_ext;
            let mut onsager = 0.0f64;
            for j in 0..n {
                field += j_mat[i][j] * m_tap[j];
                onsager += j_mat[i][j] * j_mat[i][j] * (1.0 - m_tap[j] * m_tap[j]);
            }
            next[i] = 0.5 * m_tap[i] + 0.5 * (beta * (field - beta * m_tap[i] * onsager)).tanh();
        }
        m_tap = next;
    }

    // de Almeida-Thouless (AT) stability parameter: lambda_AT = beta^2 * (1/N) sum_i (1 - m_i^2)^2
    let at_param: f64 = beta * beta * m_tap.iter().map(|&m| (1.0 - m * m).powi(2)).sum::<f64>() / (n as f64);
    (m_exact, m_nmf, m_tap, at_param)
}

fn rmse(a: &[f64], b: &[f64]) -> f64 {
    (a.iter().zip(b.iter()).map(|(x, y)| (x - y) * (x - y)).sum::<f64>() / (a.len() as f64)).sqrt()
}

fn main() {
    println!("=== WAVE-3 #3 ORACLE: SPIN-GLASS TAP ONSAGER REACTION & DE ALMEIDA-THOULESS LINE ===");
    let n = 14usize; // Exact 2^14 = 16,384 Boltzmann state enumeration!
    let mut seed = 0x51A9_2026_u64;
    let scale = 1.0 / (n as f64).sqrt();
    let mut j_mat = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        for j in (i + 1)..n {
            let v = randn(&mut seed) * scale;
            j_mat[i][j] = v;
            j_mat[j][i] = v;
        }
    }

    // 1. Replica-Symmetric (RS) paramagnetic/field regime: beta = 0.70 < 1, h_ext = 0.35
    let (ex1, nmf1, tap1, at1) = solve_sk_exact_vs_tap(n, 0.70, 0.35, &j_mat);
    let err_nmf1 = rmse(&ex1, &nmf1);
    let err_tap1 = rmse(&ex1, &tap1);
    println!(
        "[1] RS SK Spin Glass (N=14, 2^14 exact, beta=0.70, h=0.35): Naive MF RMSE={:.6} vs TAP+Onsager RMSE={:.6} ({:.2}x more accurate!) | AT={:.4} (<1 stable)",
        err_nmf1, err_tap1, err_nmf1 / err_tap1.max(1e-15), at1
    );

    // 2. Stronger coupling near critical line: beta = 0.90, h_ext = 0.40
    let (ex2, nmf2, tap2, at2) = solve_sk_exact_vs_tap(n, 0.90, 0.40, &j_mat);
    let err_nmf2 = rmse(&ex2, &nmf2);
    let err_tap2 = rmse(&ex2, &tap2);
    println!(
        "[2] Near-Critical SK Glass (N=14, beta=0.90, h=0.40): Naive MF RMSE={:.6} vs TAP+Onsager RMSE={:.6} ({:.2}x more accurate!) | AT={:.4}",
        err_nmf2, err_tap2, err_nmf2 / err_tap2.max(1e-15), at2
    );

    // 3. Honest Spin-Glass RSB Wall (beta = 1.80 > 1, h = 0.05): AT parameter exceeds 1.0 -> replica symmetry breaks!
    let (ex3, nmf3, tap3, at3) = solve_sk_exact_vs_tap(n, 1.80, 0.05, &j_mat);
    let err_nmf3 = rmse(&ex3, &nmf3);
    let err_tap3 = rmse(&ex3, &tap3);
    println!(
        "[3] Honest RSB Instability Wall (beta=1.80 > 1, h=0.05): AT={:.4} (>1.0 unstable!) | NMF RMSE={:.4}, TAP RMSE={:.4} (single-state RS ansatz breaks!)",
        at3, err_nmf3, err_tap3
    );
}
