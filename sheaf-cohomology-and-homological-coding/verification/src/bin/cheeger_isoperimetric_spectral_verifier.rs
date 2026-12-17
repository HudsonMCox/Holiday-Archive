// Pure-Rust Numerical Oracle: Cheeger-Alon-Milman Spectral Isoperimetric Inequality (lam_2 / 2 <= h(G) <= sqrt(2 lam_2))
// Zero external crates, exact normalized Laplacian Jacobi eigensolver + brute-force exact conductance h(G).

fn jacobi_eigs(mut a: Vec<Vec<f64>>) -> Vec<f64> {
    let n = a.len();
    for _ in 0..120 {
        let mut max_off = 0.0f64;
        let mut p = 0;
        let mut q = 1;
        for i in 0..n {
            for j in (i + 1)..n {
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
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i][i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

fn cheeger_audit(n: usize, edges: &[(usize, usize)]) -> (f64, f64, bool) {
    let mut deg = vec![0usize; n];
    let mut adj = vec![vec![0usize; n]; n];
    for &(u, v) in edges {
        adj[u][v] = 1;
        adj[v][u] = 1;
        deg[u] += 1;
        deg[v] += 1;
    }
    let mut l_norm = vec![vec![0.0f64; n]; n];
    for i in 0..n {
        l_norm[i][i] = 1.0;
        for j in 0..n {
            if adj[i][j] == 1 {
                l_norm[i][j] = -1.0 / ((deg[i] * deg[j]) as f64).sqrt();
            }
        }
    }
    let eigs = jacobi_eigs(l_norm);
    let lam2 = eigs[1].max(0.0);
    // Exact brute-force conductance h(G) = min_{0 < vol(S) <= vol(G)/2} |E(S, S^c)| / vol(S)
    let total_vol: usize = deg.iter().sum();
    let mut h_min = f64::INFINITY;
    for mask in 1u32..((1u32 << n) - 1) {
        let mut vol_s = 0usize;
        for i in 0..n {
            if ((mask >> i) & 1) == 1 { vol_s += deg[i]; }
        }
        if vol_s == 0 || 2 * vol_s > total_vol { continue; }
        let mut cut = 0usize;
        for &(u, v) in edges {
            let su = ((mask >> u) & 1) == 1;
            let sv = ((mask >> v) & 1) == 1;
            if su != sv { cut += 1; }
        }
        let cond = (cut as f64) / (vol_s as f64);
        if cond < h_min { h_min = cond; }
    }
    let ok = (0.5 * lam2 <= h_min + 1e-12) && (h_min <= (2.0 * lam2).sqrt() + 1e-12);
    (lam2, h_min, ok)
}

fn main() {
    println!("=== WAVE-10 #1 ORACLE: CHEEGER-ALON-MILMAN SPECTRAL ISOPERIMETRIC INEQUALITY ===");
    // 1. Complete K_8 (d=7): exact lam_2 = 8/7 = 1.142857, h = 4/7 = 0.571429 => EXACT SATURATION h == lam_2 / 2!
    let mut k8 = Vec::new();
    for i in 0..8 { for j in (i + 1)..8 { k8.push((i, j)); } }
    let (l_k8, h_k8, ok_k8) = cheeger_audit(8, &k8);

    // 2. 3D Hypercube Q_3 (n=8, d=3): exact lam_2 = 2/3 = 0.666667, h = 1/3 = 0.333333 => EXACT SATURATION h == lam_2 / 2!
    let mut q3 = Vec::new();
    for u in 0..8 {
        for bit in 0..3 {
            let v = u ^ (1 << bit);
            if u < v { q3.push((u, v)); }
        }
    }
    let (l_q3, h_q3, ok_q3) = cheeger_audit(8, &q3);

    // 3. Cycle C_12 (n=12, d=2): exact lam_2 = 1 - cos(pi/6) = 0.133975, h = 2 / 12 = 1/6 = 0.166667 (strictly inside Cheeger!)
    let mut c12 = Vec::new();
    for i in 0..12 { c12.push((i, (i + 1) % 12)); }
    let (l_c12, h_c12, ok_c12) = cheeger_audit(12, &c12);

    println!(
        "[1] Exact Cheeger Saturation on K_8 & Q_3: K_8 lam2={:.6}, h={:.6} (sat err={:.2e}, ok={}) | Q_3 lam2={:.6}, h={:.6} (sat err={:.2e}, ok={})",
        l_k8, h_k8, (h_k8 - 0.5 * l_k8).abs(), ok_k8, l_q3, h_q3, (h_q3 - 0.5 * l_q3).abs(), ok_q3
    );
    println!(
        "[2] Cycle C_12 Interior Cheeger Sandwich: lam2/2={:.6} <= h={:.6} <= sqrt(2*lam2)={:.6} (ok={})",
        0.5 * l_c12, h_c12, (2.0 * l_c12).sqrt(), ok_c12
    );

    // 4. Honest Disconnected Bottleneck Wall (K_4 + K_4 disconnected, n=8):
    // Both lam_2 = 0.000000 and h(G) = 0.000000 simultaneously vanish!
    let mut disc = Vec::new();
    for i in 0..4 { for j in (i + 1)..4 { disc.push((i, j)); disc.push((i + 4, j + 4)); } }
    let (l_disc, h_disc, ok_disc) = cheeger_audit(8, &disc);
    println!(
        "[3] Honest Disconnected Cut Wall (K_4 U K_4): lam2={:.2e}, h={:.2e} (ok={}; zero conductance <=> zero Fiedler gap!)",
        l_disc, h_disc, ok_disc
    );
}
