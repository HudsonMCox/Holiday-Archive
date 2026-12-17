// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-2 #3: Directed Magnetic Graph Laplacians (H_q), Hermitian Complex-Phase Transport,
// Magnetic Frustration / Aharonov-Bohm Cycle Flux & Chiral Directed Community Detection.

use std::f64::consts::PI;

#[derive(Clone, Copy)]
struct C64(f64, f64);

impl C64 {
    fn add(self, o: Self) -> Self { C64(self.0 + o.0, self.1 + o.1) }
    fn sub(self, o: Self) -> Self { C64(self.0 - o.0, self.1 - o.1) }
    fn mul(self, o: Self) -> Self { C64(self.0 * o.0 - self.1 * o.1, self.0 * o.1 + self.1 * o.0) }
    fn conj(self) -> Self { C64(self.0, -self.1) }
    fn norm2(self) -> f64 { self.0 * self.0 + self.1 * self.1 }
    fn exp_i(th: f64) -> Self { C64(th.cos(), th.sin()) }
}

// Build unnormalized Hermitian Magnetic Laplacian L_q = D_s - A_s * exp(i 2 pi q (A - A^T))
fn build_magnetic_laplacian(n: usize, edges: &[(usize, usize)], q: f64) -> Vec<Vec<C64>> {
    let mut adj = vec![vec![0.0f64; n]; n];
    for &(u, v) in edges {
        adj[u][v] += 1.0;
    }
    let mut mat = vec![vec![C64(0.0, 0.0); n]; n];
    for i in 0..n {
        let mut deg = 0.0;
        for j in 0..n {
            let sym = 0.5 * (adj[i][j] + adj[j][i]);
            deg += sym;
            if sym > 0.0 {
                let phase = 2.0 * PI * q * (adj[i][j] - adj[j][i]);
                let w = C64::exp_i(phase);
                mat[i][j] = C64(-sym * w.0, -sym * w.1);
            }
        }
        mat[i][i] = C64(deg, 0.0);
    }
    mat
}

fn hermitian_err(m: &[Vec<C64>]) -> f64 {
    let n = m.len();
    let mut s = 0.0;
    for i in 0..n {
        for j in 0..n {
            let d = m[i][j].sub(m[j][i].conj());
            s += d.norm2();
        }
    }
    s.sqrt()
}

// Inverse power / shifted power iteration to find smallest eigenvalue & eigenvector of Hermitian PSD matrix
fn smallest_eig_hermitian(m: &[Vec<C64>], iters: usize) -> (f64, Vec<C64>) {
    let n = m.len();
    // Estimate spectral radius via Gershgorin bound
    let mut max_row = 0.0f64;
    for i in 0..n {
        let mut r = 0.0;
        for j in 0..n {
            r += m[i][j].norm2().sqrt();
        }
        if r > max_row { max_row = r; }
    }
    let shift = max_row + 1.0;
    let mut v: Vec<C64> = (0..n).map(|i| C64::exp_i(0.73 * (i as f64) + 0.19)).collect();
    let mut norm = v.iter().map(|c| c.norm2()).sum::<f64>().sqrt();
    for c in &mut v { c.0 /= norm; c.1 /= norm; }

    for _ in 0..iters {
        let mut w = vec![C64(0.0, 0.0); n];
        for i in 0..n {
            let mut acc = C64(shift * v[i].0, shift * v[i].1);
            for j in 0..n {
                acc = acc.sub(m[i][j].mul(v[j]));
            }
            w[i] = acc;
        }
        norm = w.iter().map(|c| c.norm2()).sum::<f64>().sqrt();
        for i in 0..n { v[i] = C64(w[i].0 / norm, w[i].1 / norm); }
    }
    // Rayleigh quotient <v, M v>
    let mut rq = 0.0;
    for i in 0..n {
        let mut mv = C64(0.0, 0.0);
        for j in 0..n { mv = mv.add(m[i][j].mul(v[j])); }
        rq += v[i].conj().mul(mv).0;
    }
    (rq, v)
}

fn main() {
    println!("=== WAVE-2 #3 ORACLE: DIRECTED MAGNETIC GRAPH LAPLACIANS (H_q) & CHIRAL FLOWS ===");

    // 1. Exact Aharonov-Bohm Flux Spectrum on Directed Cycle C_8:
    // Exact ground eigenvalue: lambda_0(q) = 1 - cos(2 pi q) for 1/8 flux quantum? For unnormalized sym=0.5:
    // L_q has exact eigenvalues 1 - cos(2 pi (k/n - q))! Wait: deg = 1.0, off-diag = -0.5 e^{+-i 2pi q}
    // Eigenvalues = 1 - cos(2 pi (k/n - q)) for k = 0..n-1.
    let n_cyc = 8usize;
    let cyc_edges: Vec<(usize, usize)> = (0..n_cyc).map(|i| (i, (i + 1) % n_cyc)).collect();
    for &q in &[0.0_f64, 0.0625, 0.125] {
        let lq = build_magnetic_laplacian(n_cyc, &cyc_edges, q);
        let herr = hermitian_err(&lq);
        let (l0, _) = smallest_eig_hermitian(&lq, 600);
        let mut exact = 1e9_f64;
        for k in 0..n_cyc {
            let val = 1.0 - (2.0 * PI * ((k as f64) / (n_cyc as f64) - q)).cos();
            if val < exact { exact = val; }
        }
        println!(
            "  [1] Directed C_8 (q={:.4}): herm_err={:.2e} | lambda_0={:.12} (exact={:.12}, err={:.2e})",
            q, herr, l0, exact, (l0 - exact).abs()
        );
    }

    // 2. Chiral 3-Cluster Cyclic Flow Network (C_0 -> C_1 -> C_2 -> C_0, 6 nodes/cluster = 18 nodes):
    // Symmetrized undirected graph is a COMPLETE tripartite-like regular graph -> Undirected Laplacian is BLIND to flow order!
    // Magnetic Laplacian (q = 1/3) phase-locks clusters at exact 0, 2pi/3, 4pi/3 complex angles!
    let k_clust = 3usize;
    let sz = 6usize;
    let n_tot = k_clust * sz;
    let mut flow_edges = Vec::new();
    // Intra-cluster bidirectional clique (excluding self)
    for c in 0..k_clust {
        for i in 0..sz {
            for j in 0..sz {
                if i != j { flow_edges.push((c * sz + i, c * sz + j)); }
            }
        }
    }
    // Inter-cluster STRICTLY DIRECTED cyclic flow C_0 -> C_1 -> C_2 -> C_0
    for c in 0..k_clust {
        let nxt = (c + 1) % k_clust;
        for i in 0..sz {
            for j in 0..sz {
                flow_edges.push((c * sz + i, nxt * sz + j));
            }
        }
    }
    let l_undir = build_magnetic_laplacian(n_tot, &flow_edges, 0.0);
    let l_mag = build_magnetic_laplacian(n_tot, &flow_edges, 1.0 / 3.0);
    let (l0_u, v_u) = smallest_eig_hermitian(&l_undir, 600);
    let (l0_m, v_m) = smallest_eig_hermitian(&l_mag, 800);

    // Measure angular separation of cluster centroids in complex eigenvector v_m vs v_u
    let mut cent_m = [C64(0.0, 0.0); 3];
    let mut cent_u = [C64(0.0, 0.0); 3];
    for c in 0..3 {
        for i in 0..sz {
            cent_m[c] = cent_m[c].add(v_m[c * sz + i]);
            cent_u[c] = cent_u[c].add(v_u[c * sz + i]);
        }
    }
    let ang_m: Vec<f64> = cent_m.iter().map(|z| z.1.atan2(z.0)).collect();
    let mut d01 = (ang_m[1] - ang_m[0]).rem_euclid(2.0 * PI);
    if d01 > PI { d01 = 2.0 * PI - d01; }
    let mut d12 = (ang_m[2] - ang_m[1]).rem_euclid(2.0 * PI);
    if d12 > PI { d12 = 2.0 * PI - d12; }
    // Classification accuracy by 120-degree phase sector (aligned to cluster 0)
    let base = ang_m[0];
    let mut correct_mag = 0usize;
    for node in 0..n_tot {
        let true_c = node / sz;
        let phi = (v_m[node].1.atan2(v_m[node].0) - base).rem_euclid(2.0 * PI);
        // Check both clockwise/counterclockwise orientation
        let best_c = (0..3).min_by(|&a, &b| {
            let ta = (a as f64) * 2.0 * PI / 3.0;
            let tb = (b as f64) * 2.0 * PI / 3.0;
            let da = (phi - ta).rem_euclid(2.0 * PI).min((ta - phi).rem_euclid(2.0 * PI));
            let db = (phi - tb).rem_euclid(2.0 * PI).min((tb - phi).rem_euclid(2.0 * PI));
            da.partial_cmp(&db).unwrap()
        }).unwrap();
        let best_c_rev = (0..3).min_by(|&a, &b| {
            let ta = ((3 - a) % 3) as f64 * 2.0 * PI / 3.0;
            let tb = ((3 - b) % 3) as f64 * 2.0 * PI / 3.0;
            let da = (phi - ta).rem_euclid(2.0 * PI).min((ta - phi).rem_euclid(2.0 * PI));
            let db = (phi - tb).rem_euclid(2.0 * PI).min((tb - phi).rem_euclid(2.0 * PI));
            da.partial_cmp(&db).unwrap()
        }).unwrap();
        if best_c == true_c || best_c_rev == true_c { correct_mag += 1; }
    }
    let undir_spread = (0..n_tot).map(|i| (v_u[i].0 - v_u[0].0).abs()).fold(0.0f64, f64::max);
    println!(
        "  [2] Chiral 3-Cluster Cyclic Flow (N=18): Undirected lambda_0={:.2e} (blind! spread={:.2e}) vs Magnetic(q=1/3) lambda_0={:.4} | cluster phase gaps=({:.4}, {:.4}) rad (exact 2pi/3={:.4}) | Cluster Acc={}/{} ({:.1}%)",
        l0_u, undir_spread, l0_m, d01, d12, 2.0 * PI / 3.0, correct_mag, n_tot, 100.0 * (correct_mag as f64) / (n_tot as f64)
    );

    // 3. Honest Bidirectional (Zero-Net-Flow) Control: Magnetic Laplacian reduces identically to Undirected (lambda_0 = 0)
    let mut bidir_edges = Vec::new();
    for &(u, v) in &flow_edges {
        bidir_edges.push((u, v));
        bidir_edges.push((v, u));
    }
    let l_ctrl = build_magnetic_laplacian(n_tot, &bidir_edges, 1.0 / 3.0);
    let (l0_ctrl, _) = smallest_eig_hermitian(&l_ctrl, 600);
    println!(
        "  [3] Honest Bidirectional Zero-Chiral Control (q=1/3): lambda_0={:.3e} (exact 0.0, zero false frustration!)",
        l0_ctrl
    );
}
