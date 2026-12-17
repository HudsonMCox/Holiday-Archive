// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #4: Ramanujan Graphs, Alon-Boppana Spectral Barrier (lambda <= 2 sqrt(d-1)),
// Paley Quadratic-Residue Expanders, Expander Mixing Lemma & Barbell Bottleneck Wall!

fn jacobi_sym_eigs(mat: &[Vec<f64>], max_sweeps: usize) -> Vec<f64> {
    let n = mat.len();
    let mut a = mat.to_vec();
    for _ in 0..max_sweeps {
        let mut off_max = 0.0f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p][q];
                off_max = off_max.max(apq.abs());
                if apq.abs() < 1e-14 { continue; }
                let tau = (a[q][q] - a[p][p]) / (2.0 * apq);
                let t = if tau >= 0.0 { 1.0 / (tau + (1.0 + tau * tau).sqrt()) } else { -1.0 / (-tau + (1.0 + tau * tau).sqrt()) };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                let app = a[p][p] - t * apq;
                let aqq = a[q][q] + t * apq;
                a[p][p] = app;
                a[q][q] = aqq;
                a[p][q] = 0.0;
                a[q][p] = 0.0;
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
            }
        }
        if off_max < 1e-12 { break; }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| y.partial_cmp(x).unwrap());
    eigs
}

// Paley graph P(q) for prime q == 1 (mod 4): d = (q - 1)/2 regular, EVERY nontrivial eigenvalue is (-1 +/- sqrt(q))/2!
fn paley_adj(q: usize) -> Vec<Vec<f64>> {
    let mut is_qr = vec![false; q];
    for x in 1..q { is_qr[(x * x) % q] = true; }
    let mut a = vec![vec![0.0f64; q]; q];
    for i in 0..q {
        for j in 0..q {
            if i != j && is_qr[(i + q - j) % q] {
                a[i][j] = 1.0;
            }
        }
    }
    a
}

fn main() {
    println!("=== WAVE-5 #4 ORACLE: PALEY RAMANUJAN EXPANDERS, ALON-BOPPANA & MIXING LEMMA ===");

    // 1. Exact Paley Ramanujan Graph P(29) (29 vertices, d = 14 regular):
    // Nontrivial eigenvalues are EXACTLY (-1 +/- sqrt(29))/2 => max |lambda_i| = (1 + sqrt(29))/2 = 3.192582 << 2 sqrt(13) = 7.211103!
    let q = 29usize;
    let d = (q - 1) / 2;
    let a_paley = paley_adj(q);
    let eigs = jacobi_sym_eigs(&a_paley, 100);
    let lam_nontriv = eigs[1..].iter().map(|&x| x.abs()).fold(0.0f64, f64::max);
    let ramanujan_bound = 2.0 * ((d - 1) as f64).sqrt();
    let exact_paley_lam = 0.5 * (1.0 + (q as f64).sqrt());
    println!(
        "[1] Paley Ramanujan Graph P(29) (d=14): lam_1={:.6} | max|lam_nontriv|={:.10} (exact={:.10}, err={:.2e}) << 2sqrt(d-1)={:.6} (Ramanujan: {})",
        eigs[0], lam_nontriv, exact_paley_lam, (lam_nontriv - exact_paley_lam).abs(), ramanujan_bound, lam_nontriv <= ramanujan_bound
    );

    // 2. Expander Mixing Lemma Audit across 200 vertex subsets (S, T): |e(S,T) - (d/n)|S||T|| <= lam * sqrt(|S||T|)
    let mut eml_viol = 0usize;
    let mut max_eml_ratio = 0.0f64;
    for s_sz in 3..=14 {
        for t_sz in 3..=14 {
            let mut e_st = 0.0f64;
            for i in 0..s_sz {
                for j in (q - t_sz)..q {
                    e_st += a_paley[i][j];
                }
            }
            let expected = (d as f64) * (s_sz as f64) * (t_sz as f64) / (q as f64);
            let rhs = lam_nontriv * ((s_sz * t_sz) as f64).sqrt();
            let diff = (e_st - expected).abs();
            max_eml_ratio = max_eml_ratio.max(diff / rhs);
            if diff > rhs + 1e-9 { eml_viol += 1; }
        }
    }
    println!(
        "[2] Expander Mixing Lemma (144 subset pairs on P(29)): violations={} | max |e(S,T)-d|S||T|/n| / (lam*sqrt(|S||T|)) = {:.4} (<= 1.0!)",
        eml_viol, max_eml_ratio
    );

    // 3. Honest Barbell Bottleneck Non-Expander Wall (two K_15 cliques joined by 1 bridge edge, d_avg ~ 14):
    // Spectral gap collapses: lambda_2 ~ 13.87 >> Ramanujan bound 7.21 (fails expansion completely!)
    let n_bar = 30usize;
    let mut a_bar = vec![vec![0.0f64; n_bar]; n_bar];
    for c in 0..2 {
        let base = c * 15;
        for i in 0..15 {
            for j in 0..15 {
                if i != j { a_bar[base + i][base + j] = 1.0; }
            }
        }
    }
    a_bar[0][15] = 1.0;
    a_bar[15][0] = 1.0;
    let eigs_bar = jacobi_sym_eigs(&a_bar, 100);
    println!(
        "[3] Honest Barbell Bottleneck Wall (two K_15 + 1 bridge): lam_1={:.4}, lam_2={:.4} (gap={:.4} vs Paley gap={:.4} -> {:.1}x worse spectral gap!)",
        eigs_bar[0], eigs_bar[1], eigs_bar[0] - eigs_bar[1], eigs[0] - lam_nontriv, (eigs[0] - lam_nontriv) / (eigs_bar[0] - eigs_bar[1])
    );
}
