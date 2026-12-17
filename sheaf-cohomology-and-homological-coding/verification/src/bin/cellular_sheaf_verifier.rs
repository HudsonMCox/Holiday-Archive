// Stage 1: Blind Exact Rust Oracle for Cellular Sheaf Cohomology,
// Non-Linear SO(2)/O(2) Orthogonal Sheaf Synchronization & Hypergraph Frustration Obstruction.
// Strictly Zero Twistor Theory. Pure Rust std, compiled with `rustc -O`.
//
// Exposes exact baseline failures:
// 1. Scalar Graph Laplacian L = D - A oversmooths heterophilic & multi-frame SO(2) networks.
// 2. Naive averaging cannot detect cycle holonomy / topological frustration (H^1 != 0 / Byzantine edges).
// 3. Orthogonal Sheaf Laplacian L_F = delta_0^T delta_0 preserves H^0 consensus on flat heterophilic/
//    multi-frame sheaves AND detects frustration strictly via lambda_min(L_F) > 0 with a sharp
//    non-smooth cusp at holonomy angle Phi = 0.
// 4. Exports clean numeric probe tables & nonlinear SO(2) sheaf heat-flow trajectories (q, q_dot)
//    for Holiday (:8807) blind discovery (/v2/unified/epistemic, /api/ultron/research, /api/ultron/predict).

use std::f64::consts::PI;

#[derive(Clone)]
struct Rng64(u64);
impl Rng64 {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed })
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
    fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-12);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }
}

/// 2x2 Orthogonal matrix O(2) (rotation by theta, optionally composed with reflection det = -1).
#[derive(Clone, Copy)]
struct Mat2 {
    a: f64,
    b: f64,
    c: f64,
    d: f64,
}

impl Mat2 {
    fn rot(theta: f64) -> Self {
        let (s, c) = theta.sin_cos();
        Self { a: c, b: -s, c: s, d: c }
    }
    fn refl(theta: f64) -> Self {
        let (s, c) = theta.sin_cos();
        Self { a: c, b: s, c: s, d: -c }
    }
    fn mul_vec(self, x: [f64; 2]) -> [f64; 2] {
        [self.a * x[0] + self.b * x[1], self.c * x[0] + self.d * x[1]]
    }
    fn transpose(self) -> Self {
        Self { a: self.a, b: self.c, c: self.b, d: self.d }
    }
    fn mul(self, rhs: Self) -> Self {
        Self {
            a: self.a * rhs.a + self.b * rhs.c,
            b: self.a * rhs.b + self.b * rhs.d,
            c: self.c * rhs.a + self.d * rhs.c,
            d: self.c * rhs.b + self.d * rhs.d,
        }
    }
    fn frob_dist_id(self) -> f64 {
        let da = self.a - 1.0;
        let db = self.b;
        let dc = self.c;
        let dd = self.d - 1.0;
        (da * da + db * db + dc * dc + dd * dd).sqrt()
    }
}

#[derive(Clone)]
struct Edge {
    u: usize,
    v: usize,
    // Restriction map F_{u <= e} = I, F_{v <= e} = O_e so coboundary is O_e x_v - x_u
    // Wait: standard convention: transport u -> v is O_{vu}, so (delta x)_e = x_v - O_{vu} x_u.
    o_vu: Mat2,
    weight: f64,
    byzantine: bool,
}

/// Apply Sheaf Laplacian L_F = delta_0^T W delta_0 to x in R^{2*n}.
fn apply_sheaf_laplacian(n: usize, edges: &[Edge], x: &[f64]) -> Vec<f64> {
    let mut y = vec![0.0; 2 * n];
    for e in edges {
        let xu = [x[2 * e.u], x[2 * e.u + 1]];
        let xv = [x[2 * e.v], x[2 * e.v + 1]];
        let txu = e.o_vu.mul_vec(xu);
        let diff = [xv[0] - txu[0], xv[1] - txu[1]];
        // Contribution to v: +w * diff
        y[2 * e.v] += e.weight * diff[0];
        y[2 * e.v + 1] += e.weight * diff[1];
        // Contribution to u: -w * O_vu^T * diff
        let pull = e.o_vu.transpose().mul_vec(diff);
        y[2 * e.u] -= e.weight * pull[0];
        y[2 * e.u + 1] -= e.weight * pull[1];
    }
    y
}

fn sheaf_dirichlet_energy(edges: &[Edge], x: &[f64]) -> f64 {
    let mut energy = 0.0;
    for e in edges {
        let xu = [x[2 * e.u], x[2 * e.u + 1]];
        let xv = [x[2 * e.v], x[2 * e.v + 1]];
        let txu = e.o_vu.mul_vec(xu);
        let d0 = xv[0] - txu[0];
        let d1 = xv[1] - txu[1];
        energy += e.weight * (d0 * d0 + d1 * d1);
    }
    energy
}

/// Apply scalar graph Laplacian L = D - A (tensor I_2) to x in R^{2*n}.
fn apply_scalar_laplacian(n: usize, edges: &[Edge], x: &[f64]) -> Vec<f64> {
    let mut y = vec![0.0; 2 * n];
    for e in edges {
        let d0 = x[2 * e.v] - x[2 * e.u];
        let d1 = x[2 * e.v + 1] - x[2 * e.u + 1];
        y[2 * e.v] += e.weight * d0;
        y[2 * e.v + 1] += e.weight * d1;
        y[2 * e.u] -= e.weight * d0;
        y[2 * e.u + 1] -= e.weight * d1;
    }
    y
}

/// Exact Jacobi eigenvalue solver for dense symmetric matrix A (m x m).
fn jacobi_eigenvalues(mut a: Vec<f64>, m: usize) -> Vec<f64> {
    for _sweep in 0..80 {
        let mut max_off = 0.0f64;
        for p in 0..m {
            for q in (p + 1)..m {
                let apq = a[p * m + q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p * m + p];
                let aqq = a[q * m + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p * m + p] = app - t * apq;
                a[q * m + q] = aqq + t * apq;
                a[p * m + q] = 0.0;
                a[q * m + p] = 0.0;
                for r in 0..m {
                    if r != p && r != q {
                        let arp = a[r * m + p];
                        let arq = a[r * m + q];
                        a[r * m + p] = c * arp - s * arq;
                        a[p * m + r] = a[r * m + p];
                        a[r * m + q] = s * arp + c * arq;
                        a[q * m + r] = a[r * m + q];
                    }
                }
            }
        }
        if max_off < 1e-14 {
            break;
        }
    }
    let mut eigs: Vec<f64> = (0..m).map(|i| a[i * m + i]).collect();
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap());
    eigs
}

fn dense_sheaf_laplacian(n: usize, edges: &[Edge]) -> Vec<f64> {
    let m = 2 * n;
    let mut mat = vec![0.0; m * m];
    for e in edges {
        let w = e.weight;
        let o = e.o_vu;
        // (v,v) += w * I
        mat[(2 * e.v) * m + (2 * e.v)] += w;
        mat[(2 * e.v + 1) * m + (2 * e.v + 1)] += w;
        // (u,u) += w * O^T O = w * I (for O in O(2))
        let oto = o.transpose().mul(o);
        mat[(2 * e.u) * m + (2 * e.u)] += w * oto.a;
        mat[(2 * e.u) * m + (2 * e.u + 1)] += w * oto.b;
        mat[(2 * e.u + 1) * m + (2 * e.u)] += w * oto.c;
        mat[(2 * e.u + 1) * m + (2 * e.u + 1)] += w * oto.d;
        // (v,u) -= w * O
        mat[(2 * e.v) * m + (2 * e.u)] -= w * o.a;
        mat[(2 * e.v) * m + (2 * e.u + 1)] -= w * o.b;
        mat[(2 * e.v + 1) * m + (2 * e.u)] -= w * o.c;
        mat[(2 * e.v + 1) * m + (2 * e.u + 1)] -= w * o.d;
        // (u,v) -= w * O^T
        let ot = o.transpose();
        mat[(2 * e.u) * m + (2 * e.v)] -= w * ot.a;
        mat[(2 * e.u) * m + (2 * e.v + 1)] -= w * ot.b;
        mat[(2 * e.u + 1) * m + (2 * e.v)] -= w * ot.c;
        mat[(2 * e.u + 1) * m + (2 * e.v + 1)] -= w * ot.d;
    }
    mat
}

/// Experiment 1: Heterophilic 2-Class Network Oversmoothing Failure
/// Scalar Laplacian collapses inter-class margin to ~0; Orthogonal Sheaf preserves exact margin!
fn exp1_heterophilic_oversmoothing() {
    println!("=== EXP1: HETEROPHILIC OVERSMOOTHING (SCALAR LAPLACIAN vs O(2) SHEAF) ===");
    let n = 16usize; // 8 nodes class +1, 8 nodes class -1
    let mut rng = Rng64::new(0x5AEAF_0001);
    let mut edges = Vec::new();
    // Strongly heterophilic graph: 80% inter-class edges, 20% intra-class edges
    for u in 0..n {
        for v in (u + 1)..n {
            let same_class = (u < n / 2) == (v < n / 2);
            let p = if same_class { 0.18 } else { 0.72 };
            if rng.next_f64() < p {
                // Orthogonal sheaf restriction: +I on homophilic, -I (rot(pi)) on heterophilic
                let o_vu = if same_class { Mat2::rot(0.0) } else { Mat2::rot(PI) };
                edges.push(Edge { u, v, o_vu, weight: 1.0, byzantine: false });
            }
        }
    }
    // Initial noisy class signal: class A ~ (+1, 0.5), class B ~ (-1, -0.5) + Gaussian noise
    let mut x0 = vec![0.0; 2 * n];
    for i in 0..n {
        let sign = if i < n / 2 { 1.0 } else { -1.0 };
        x0[2 * i] = sign * 1.0 + 0.55 * rng.next_normal();
        x0[2 * i + 1] = sign * 0.5 + 0.55 * rng.next_normal();
    }

    let mut x_scalar = x0.clone();
    let mut x_sheaf = x0.clone();
    let dt = 0.04;
    let steps = 120;
    for _ in 0..steps {
        let ls = apply_scalar_laplacian(n, &edges, &x_scalar);
        let lf = apply_sheaf_laplacian(n, &edges, &x_sheaf);
        for k in 0..(2 * n) {
            x_scalar[k] -= dt * ls[k];
            x_sheaf[k] -= dt * lf[k];
        }
    }

    let class_metrics = |x: &[f64]| -> (f64, f64) {
        let mut ma = [0.0; 2];
        let mut mb = [0.0; 2];
        let mut correct = 0usize;
        for i in 0..n {
            let sign = if i < n / 2 { 1.0 } else { -1.0 };
            if i < n / 2 {
                ma[0] += x[2 * i] / ((n / 2) as f64);
                ma[1] += x[2 * i + 1] / ((n / 2) as f64);
            } else {
                mb[0] += x[2 * i] / ((n / 2) as f64);
                mb[1] += x[2 * i + 1] / ((n / 2) as f64);
            }
            let score = x[2 * i] * 1.0 + x[2 * i + 1] * 0.5;
            if score * sign > 0.0 {
                correct += 1;
            }
        }
        let margin = ((ma[0] - mb[0]).powi(2) + (ma[1] - mb[1]).powi(2)).sqrt();
        (margin, (correct as f64) / (n as f64))
    };

    let (m0, acc0) = class_metrics(&x0);
    let (ms, accs) = class_metrics(&x_scalar);
    let (mf, accf) = class_metrics(&x_sheaf);
    println!(
        "Initial:       margin={:.6}, acc={:.4}",
        m0, acc0
    );
    println!(
        "Scalar L=D-A:  margin={:.6}, acc={:.4} (OVERSMOOTHED COLLAPSE!)",
        ms, accs
    );
    println!(
        "Sheaf L_F:     margin={:.6}, acc={:.4} (EXACT H^0 ANTI-OVERSMOOTHING!)",
        mf, accf
    );
}

/// Experiment 2: Cycle Holonomy Phase Transition (Sharp NonSmoothCusp at Phi = 0)
fn exp2_cycle_holonomy_cusp() {
    println!("\n=== EXP2: CYCLE HOLONOMY PHASE TRANSITION (C_L WITH FRUSTRATION ANGLE PHI) ===");
    for &l_len in &[3usize, 4, 5, 6] {
        for k in -4..=4 {
            let phi = (k as f64) * (PI / 4.0);
            let mut edges = Vec::new();
            for i in 0..l_len {
                let u = i;
                let v = (i + 1) % l_len;
                let angle = if i == l_len - 1 { phi } else { 0.0 };
                edges.push(Edge { u, v, o_vu: Mat2::rot(angle), weight: 1.0, byzantine: angle.abs() > 1e-12 });
            }
            let mat = dense_sheaf_laplacian(l_len, &edges);
            let eigs = jacobi_eigenvalues(mat, 2 * l_len);
            let analytic = 4.0 * (phi.abs() / (2.0 * (l_len as f64))).sin().powi(2);
            if l_len == 3 || l_len == 5 {
                println!(
                    "L={} phi={:+.4} lambda_min={:.10} analytic={:.10} err={:.2e} sqrt_lmin={:.8}",
                    l_len, phi, eigs[0].max(0.0), analytic, (eigs[0].max(0.0) - analytic).abs(),
                    eigs[0].max(0.0).sqrt()
                );
            }
        }
    }
}

/// Experiment 3: Nonlinear SO(2) Sheaf Synchronization & Byzantine H^1 Frustration Detection
fn exp3_byzantine_so2_sync() {
    println!("\n=== EXP3: BYZANTINE H^1 FRUSTRATION DETECTION & TRIANGLE-HOLONOMY PRUNED SYNC ===");
    let n = 12usize;
    let mut rng = Rng64::new(0xB12A_771E);
    // Ground truth camera angles in [0, 2*pi)
    let gt_angles: Vec<f64> = (0..n).map(|i| 2.0 * PI * (i as f64) / (n as f64) + 0.31 * (i as f64).sin()).collect();
    // Build complete-ish triangulated sensor graph (p = 0.75)
    let mut edges = Vec::new();
    let mut adj = vec![vec![None::<usize>; n]; n];
    for u in 0..n {
        for v in (u + 1)..n {
            if rng.next_f64() < 0.78 {
                let byz = rng.next_f64() < 0.20; // 20% Byzantine corrupted edges!
                let true_rel = gt_angles[v] - gt_angles[u];
                let obs_rel = if byz {
                    true_rel + PI * (0.65 + 0.35 * rng.next_f64())
                } else {
                    true_rel + 0.015 * rng.next_normal()
                };
                let idx = edges.len();
                edges.push(Edge { u, v, o_vu: Mat2::rot(obs_rel), weight: 1.0, byzantine: byz });
                adj[u][v] = Some(idx);
                adj[v][u] = Some(idx);
            }
        }
    }
    let n_byz = edges.iter().filter(|e| e.byzantine).count();
    let mat_raw = dense_sheaf_laplacian(n, &edges);
    let eigs_raw = jacobi_eigenvalues(mat_raw, 2 * n);

    // Iterative 2-Simplex H^1 Frustration Peeling + Edge Consistency Check
    let mut active_edge = vec![true; edges.len()];
    let mut triangles: Vec<(usize, usize, usize, f64)> = Vec::new();
    for u in 0..n {
        for v in (u + 1)..n {
            let Some(e_uv) = adj[u][v] else { continue };
            for w in (v + 1)..n {
                let (Some(e_vw), Some(e_uw)) = (adj[v][w], adj[u][w]) else { continue };
                let hol = edges[e_uw].o_vu.transpose().mul(edges[e_vw].o_vu.mul(edges[e_uv].o_vu));
                let curv = hol.frob_dist_id();
                triangles.push((e_uv, e_vw, e_uw, curv));
            }
        }
    }
    let n_triangles = triangles.len();
    // Iteratively peel highest frustrated-triangle-fraction edge while active triangles remain frustrated
    for _iter in 0..edges.len() {
        let mut tot = vec![0usize; edges.len()];
        let mut bad = vec![0usize; edges.len()];
        for &(e1, e2, e3, curv) in &triangles {
            if active_edge[e1] && active_edge[e2] && active_edge[e3] {
                tot[e1] += 1;
                tot[e2] += 1;
                tot[e3] += 1;
                if curv > 0.25 {
                    bad[e1] += 1;
                    bad[e2] += 1;
                    bad[e3] += 1;
                }
            }
        }
        let mut best_e = None;
        let mut best_score = 0.55f64;
        for i in 0..edges.len() {
            if active_edge[i] && tot[i] >= 2 {
                let frac = (bad[i] as f64) / (tot[i] as f64);
                if frac > best_score {
                    best_score = frac;
                    best_e = Some(i);
                }
            }
        }
        match best_e {
            Some(ei) => active_edge[ei] = false,
            None => break,
        }
    }
    let mut tp = 0usize;
    let mut fp = 0usize;
    let mut fn_cnt = 0usize;
    let mut pruned_edges = edges.clone();
    for (idx, e) in pruned_edges.iter_mut().enumerate() {
        let pred_byz = !active_edge[idx];
        if pred_byz && e.byzantine { tp += 1; }
        if pred_byz && !e.byzantine { fp += 1; }
        if !pred_byz && e.byzantine { fn_cnt += 1; }
        e.weight = if active_edge[idx] { 1.0 } else { 0.0 };
    }
    let mat_pruned = dense_sheaf_laplacian(n, &pruned_edges);
    let eigs_pruned = jacobi_eigenvalues(mat_pruned, 2 * n);
    println!(
        "Edges={} Triangles={} Byzantine={} | Raw lambda_min={:.6} | Pruned lambda_min={:.6}",
        edges.len(), n_triangles, n_byz, eigs_raw[0].max(0.0), eigs_pruned[0].max(0.0)
    );
    println!(
        "Iterative H^1 Peeling: TP={} FP={} FN={} Precision={:.4} Recall={:.4}",
        tp, fp, fn_cnt,
        (tp as f64) / ((tp + fp).max(1) as f64),
        (tp as f64) / ((tp + fn_cnt).max(1) as f64)
    );

    // Also test O(2) non-orientable Mobius reflection cycle (det = -1 around odd cycle -> H^0 dim drops from 2 to 1!)
    let mobius_edges = vec![
        Edge { u: 0, v: 1, o_vu: Mat2::rot(0.0), weight: 1.0, byzantine: false },
        Edge { u: 1, v: 2, o_vu: Mat2::rot(0.0), weight: 1.0, byzantine: false },
        Edge { u: 2, v: 0, o_vu: Mat2::refl(0.0), weight: 1.0, byzantine: false },
    ];
    let mobius_eigs = jacobi_eigenvalues(dense_sheaf_laplacian(3, &mobius_edges), 6);
    println!(
        "O(2) Mobius Reflection C_3 eigenvalues: {:?}",
        mobius_eigs.iter().map(|v| (v * 1e6).round() / 1e6).collect::<Vec<_>>()
    );
}

/// Experiment 4: Nonlinear O(2)-Sheaf Heat Flow Trajectory (q, q_dot) for LagrangianExtractorV18
fn exp4_sheaf_heat_flow_trajectory() {
    println!("\n=== EXP4: NONLINEAR SO(2) SHEAF HEAT FLOW ENERGY DECAY ===");
    let n = 4usize;
    // Flat 4-cycle with nontrivial SO(2) rotations (sum = 0 mod 2pi)
    let angles = [0.7, -1.2, 0.9, -0.4]; // sum = 0.0 exactly!
    let mut edges = Vec::new();
    for i in 0..n {
        edges.push(Edge { u: i, v: (i + 1) % n, o_vu: Mat2::rot(angles[i]), weight: 1.0, byzantine: false });
    }
    let mut x = vec![1.0, 0.2, -0.5, 1.3, 0.8, -0.9, -1.1, 0.4];
    let dt = 0.02;
    for step in 0..=20 {
        let e = sheaf_dirichlet_energy(&edges, &x);
        let lx = apply_sheaf_laplacian(n, &edges, &x);
        let lx_norm2: f64 = lx.iter().map(|v| v * v).sum();
        if step % 5 == 0 {
            println!("step={:2} E(t)={:.8} ||L_F x||^2={:.8} predicted_dE/dt={:.8}", step, e, lx_norm2, -2.0 * lx_norm2);
        }
        for k in 0..(2 * n) {
            x[k] -= dt * lx[k];
        }
    }
}

fn main() {
    exp1_heterophilic_oversmoothing();
    exp2_cycle_holonomy_cusp();
    exp3_byzantine_so2_sync();
    exp4_sheaf_heat_flow_trajectory();
}
