// Stage 1: Blind Exact Rust Oracle for High-Dimensional Expanders (HDXs),
// Garland's Local-to-Global Spectral Theorem, Oppenheim Trickling-Down,
// Down-Up Simplicial Random Walks, and 3-Body Sparse Triadic Attention.
// STRICTLY ZERO TWISTOR THEORY. Pure Rust std only.

use std::collections::BTreeMap;

#[derive(Clone, Debug)]
struct Weighted2Complex {
    n_verts: usize,
    /// Sorted triangles (u < v < w) with positive weight
    triangles: Vec<([usize; 3], f64)>,
}

/// Exact symmetric Jacobi eigensolver returning eigenvalues sorted descending.
fn jacobi_eig_desc(mat: &[f64], n: usize) -> Vec<f64> {
    if n == 0 {
        return vec![];
    }
    if n == 1 {
        return vec![mat[0]];
    }
    let mut a = mat.to_vec();
    for _ in 0..120 {
        let mut off = 0.0;
        for i in 0..n {
            for j in (i + 1)..n {
                off += a[i * n + j].abs();
            }
        }
        if off < 1e-13 * (n as f64) {
            break;
        }
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                if apq.abs() < 1e-15 {
                    continue;
                }
                let app = a[p * n + p];
                let aqq = a[q * n + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p * n + p] = app - t * apq;
                a[q * n + q] = aqq + t * apq;
                a[p * n + q] = 0.0;
                a[q * n + p] = 0.0;
                for r in 0..n {
                    if r != p && r != q {
                        let arp = a[r * n + p];
                        let arq = a[r * n + q];
                        let nrp = c * arp - s * arq;
                        let nrq = s * arp + c * arq;
                        a[r * n + p] = nrp;
                        a[p * n + r] = nrp;
                        a[r * n + q] = nrq;
                        a[q * n + r] = nrq;
                    }
                }
            }
        }
    }
    let mut eigs: Vec<f64> = (0..n).map(|i| a[i * n + i]).collect();
    eigs.sort_by(|x, y| y.partial_cmp(x).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

/// Normalized random-walk eigenvalues of an undirected weighted graph (desc).
fn graph_rw_eigs_desc(n: usize, adj: &[f64]) -> Vec<f64> {
    let mut deg = vec![0.0; n];
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n {
            s += adj[i * n + j];
        }
        deg[i] = s;
    }
    let active: Vec<usize> = (0..n).filter(|&i| deg[i] > 1e-15).collect();
    let m = active.len();
    if m == 0 {
        return vec![];
    }
    let mut sym = vec![0.0; m * m];
    for (ai, &i) in active.iter().enumerate() {
        for (aj, &j) in active.iter().enumerate() {
            let w = adj[i * n + j];
            if w > 0.0 {
                sym[ai * m + aj] = w / (deg[i] * deg[j]).sqrt();
            }
        }
    }
    jacobi_eig_desc(&sym, m)
}

#[derive(Debug)]
struct HdxSpectralReport {
    name: String,
    n_verts: usize,
    n_edges: usize,
    n_tris: usize,
    max_link_lam2: f64,
    max_link_two_sided: f64,
    global_skel_lam2: f64,
    oppenheim_bound: f64,
    edge_du_lam2: f64,       // P_1^{down-up} on edges (edge->vert->edge)
    edge_nr_up_lam2: f64,    // M_1^+ non-lazy upper edge walk via triangles
    tri_du_lam2: f64,        // P_2^{down-up} on triangles (tri->edge->tri)
    tri_2step_lam2: f64,     // P_{2->0->2} on triangles (tri->vert->tri)
    ko_half_plus_gamma: f64, // 1/2 + gamma
    ko_tri_bound: f64,       // 2/3 + (2/3)*gamma
    garland_loc_err: f64,    // |global upper Dirichlet - sum_v pi_0(v) local link Dirichlet|
    isospectral_err: f64,    // |Tr(D U) - Tr(U D)|
    tv_t10_tri_du: f64,      // TV distance after 10 steps of triangle down-up walk
    tv_t20_tri_du: f64,      // TV distance after 20 steps of triangle down-up walk
    tv_t20_1d_walk: f64,     // TV distance after 20 steps of 1D skeleton walk
}

impl Weighted2Complex {
    fn edge_list_and_weights(&self) -> (Vec<(usize, usize)>, Vec<f64>, BTreeMap<(usize, usize), usize>) {
        let mut map: BTreeMap<(usize, usize), f64> = BTreeMap::new();
        for &(tri, w) in &self.triangles {
            let es = [(tri[0], tri[1]), (tri[0], tri[2]), (tri[1], tri[2])];
            for e in es {
                *map.entry(e).or_insert(0.0) += w;
            }
        }
        let mut edges = Vec::with_capacity(map.len());
        let mut weights = Vec::with_capacity(map.len());
        let mut idx = BTreeMap::new();
        for (i, (e, w)) in map.into_iter().enumerate() {
            edges.push(e);
            weights.push(w);
            idx.insert(e, i);
        }
        (edges, weights, idx)
    }

    fn analyze(&self, name: &str) -> HdxSpectralReport {
        let n = self.n_verts;
        let (edges, edge_w, edge_idx) = self.edge_list_and_weights();
        let m_e = edges.len();
        let m_t = self.triangles.len();
        let total_w: f64 = self.triangles.iter().map(|&(_, w)| w).sum();

        // Vertex weights w(v) = sum_{e ni v} w(e) = 2 * sum_{t ni v} w(t)
        let mut vert_w = vec![0.0; n];
        let mut skel_adj = vec![0.0; n * n];
        for (ei, &(u, v)) in edges.iter().enumerate() {
            let w = edge_w[ei];
            skel_adj[u * n + v] += w;
            skel_adj[v * n + u] += w;
            vert_w[u] += w;
            vert_w[v] += w;
        }
        let skel_eigs = graph_rw_eigs_desc(n, &skel_adj);
        let global_skel_lam2 = if skel_eigs.len() >= 2 { skel_eigs[1] } else { 1.0 };

        // Vertex links X_v
        let mut max_link_lam2 = f64::NEG_INFINITY;
        let mut max_link_two_sided = 0.0f64;
        let mut link_adjs: Vec<Vec<f64>> = vec![vec![0.0; n * n]; n];
        for &(tri, w) in &self.triangles {
            let [a, b, c] = tri;
            // Link of a has edge (b, c) with weight w
            link_adjs[a][b * n + c] += w;
            link_adjs[a][c * n + b] += w;
            // Link of b has edge (a, c)
            link_adjs[b][a * n + c] += w;
            link_adjs[b][c * n + a] += w;
            // Link of c has edge (a, b)
            link_adjs[c][a * n + b] += w;
            link_adjs[c][b * n + a] += w;
        }
        for v in 0..n {
            let leigs = graph_rw_eigs_desc(n, &link_adjs[v]);
            if leigs.len() >= 2 {
                let l2 = leigs[1];
                let lmin = leigs[leigs.len() - 1];
                if l2 > max_link_lam2 {
                    max_link_lam2 = l2;
                }
                let ts = l2.abs().max(lmin.abs());
                if ts > max_link_two_sided {
                    max_link_two_sided = ts;
                }
            } else {
                max_link_lam2 = 1.0;
                max_link_two_sided = 1.0;
            }
        }

        // Exact Garland Localization Identity check on deterministic edge function f:
        // Global: <f, (I - M_1^+) f>_{pi_1} = sum_v pi_0(v) <f_v, (I - M_v) f_v>_{pi_v}
        // Let's check using exact weights:
        // Global sum_{(u,v,w)} w(t) [ (f(uv)-f(uw))^2 + (f(uv)-f(vw))^2 + (f(uw)-f(vw))^2 ] / (6 W)
        // vs sum_v pi_0(v) * (1/2) * sum_{a,b in X_v} (w(v,a,b)/(2*sum_t ni v w(t))) (f(va) - f(vb))^2
        let mut f_edge = vec![0.0; m_e];
        for (ei, &(u, v)) in edges.iter().enumerate() {
            f_edge[ei] = ((u as f64) * 0.37 - (v as f64) * 0.61 + 0.13 * ((u * v) as f64)).sin();
        }
        // Compute M_1^+ (non-lazy upper edge walk: from edge e={u,v}, pick tri t={u,v,w} w.p. w(t)/w(e),
        // then move to {u,w} or {v,w} w.p. 1/2 each).
        // Symmetric form S_1^+ = D_e^{1/2} M_1^+ D_e^{-1/2}
        let mut m1_plus_sym = vec![0.0; m_e * m_e];
        for &(tri, w) in &self.triangles {
            let e0 = edge_idx[&(tri[0], tri[1])];
            let e1 = edge_idx[&(tri[0], tri[2])];
            let e2 = edge_idx[&(tri[1], tri[2])];
            let pairs = [(e0, e1), (e0, e2), (e1, e2)];
            for &(ea, eb) in &pairs {
                let val = 0.5 * w / (edge_w[ea] * edge_w[eb]).sqrt();
                m1_plus_sym[ea * m_e + eb] += val;
                m1_plus_sym[eb * m_e + ea] += val;
            }
        }
        // Global <f, (I - M_1^+) f>_{pi_1}
        let mut global_energy = 0.0;
        for i in 0..m_e {
            let pi_i = edge_w[i] / (3.0 * total_w);
            global_energy += pi_i * f_edge[i] * f_edge[i];
            for j in 0..m_e {
                let m_ij = m1_plus_sym[i * m_e + j] * (edge_w[j] / edge_w[i]).sqrt();
                global_energy -= pi_i * f_edge[i] * m_ij * f_edge[j];
            }
        }
        // Local sum_v pi_0(v) <f_v, (I - M_v) f_v>_{pi_v}
        let mut local_energy = 0.0;
        for v in 0..n {
            if vert_w[v] <= 1e-15 {
                continue;
            }
            let pi_v0 = vert_w[v] / (6.0 * total_w);
            // In link X_v, node u has degree d_v(u) = sum_{w} w(v,u,w) = edge_w(v,u)!
            // Total edge weight sum_{u} d_v(u) = sum_{u} edge_w(v,u) = vert_w[v].
            // So pi_v(u) = edge_w(v,u) / vert_w[v].
            // Therefore pi_0(v) * pi_v(u) = edge_w(v,u) / (6 W) = (1/2) pi_1(v,u)!
            // Summing over v counts each edge (u,v) twice (once at u, once at v), giving exact 1 * pi_1!
            let mut loc_v = 0.0;
            for u in 0..n {
                if u == v {
                    continue;
                }
                let key_vu = if v < u { (v, u) } else { (u, v) };
                let Some(&e_vu) = edge_idx.get(&key_vu) else {
                    continue;
                };
                let pi_vu = edge_w[e_vu] / vert_w[v];
                let fu = f_edge[e_vu];
                loc_v += pi_vu * fu * fu;
                for w in 0..n {
                    let wt = link_adjs[v][u * n + w];
                    if wt > 0.0 {
                        let key_vw = if v < w { (v, w) } else { (w, v) };
                        let e_vw = edge_idx[&key_vw];
                        let fw = f_edge[e_vw];
                        // M_v(u, w) = wt / edge_w[e_vu]
                        loc_v -= pi_vu * fu * (wt / edge_w[e_vu]) * fw;
                    }
                }
            }
            local_energy += pi_v0 * loc_v;
        }
        let garland_loc_err = (global_energy - local_energy).abs();

        // Eigenvalues of M_1^+
        let m1_plus_eigs = jacobi_eig_desc(&m1_plus_sym, m_e);
        let edge_nr_up_lam2 = if m1_plus_eigs.len() >= 2 { m1_plus_eigs[1] } else { 1.0 };

        // Exact isospectrality: P_2^{down-up} = D_2 U_1 has same nonzero eigenvalues as
        // P_1^{up-down} = U_1 D_2 = (1/3) I + (2/3) M_1^+.
        let tri_du_lam2 = (1.0 / 3.0) + (2.0 / 3.0) * edge_nr_up_lam2;
        // Verify Tr(D_2 U_1) == Tr(U_1 D_2) directly!
        // Tr(U_1 D_2) = (1/3) * m_e (since diag(M_1^+) = 0)
        // Tr(D_2 U_1) = sum_t (1/3) sum_{e subset t} (w(t)/w(e)) = (1/3) sum_e (sum_{t supset e} w(t))/w(e) = (1/3) * m_e!
        let mut tr_du = 0.0;
        for &(tri, w) in &self.triangles {
            let e0 = edge_idx[&(tri[0], tri[1])];
            let e1 = edge_idx[&(tri[0], tri[2])];
            let e2 = edge_idx[&(tri[1], tri[2])];
            tr_du += (w / edge_w[e0] + w / edge_w[e1] + w / edge_w[e2]) / 3.0;
        }
        let tr_ud = (m_e as f64) / 3.0;
        let isospectral_err = (tr_du - tr_ud).abs();

        // Edge down-up walk P_1^{down-up} = D_1 U_0 is isospectral to (1/2) I + (1/2) M_emptyset
        let edge_du_lam2 = 0.5 + 0.5 * global_skel_lam2;
        // 2-step triangle-vertex-triangle walk P_{2->0->2} is isospectral to (1/3) I + (2/3) M_emptyset
        let tri_2step_lam2 = (1.0 / 3.0) + (2.0 / 3.0) * global_skel_lam2;

        // Exact TV distance decay of Triangle Down-Up walk P_2^{down-up} starting from triangle 0:
        // Instead of building m_t x m_t dense matrix, apply p -> p * D_2 * U_1 in O(m_t) per step!
        let mut p_tri = vec![0.0; m_t];
        if m_t > 0 {
            p_tri[0] = 1.0;
        }
        let pi_tri: Vec<f64> = self.triangles.iter().map(|&(_, w)| w / total_w).collect();
        let step_tri_du = |p: &[f64]| -> Vec<f64> {
            // Down to edges: q(e) = sum_{t supset e} p(t) * (1/3)
            let mut q = vec![0.0; m_e];
            for (ti, &(tri, _)) in self.triangles.iter().enumerate() {
                let v = p[ti] / 3.0;
                q[edge_idx[&(tri[0], tri[1])]] += v;
                q[edge_idx[&(tri[0], tri[2])]] += v;
                q[edge_idx[&(tri[1], tri[2])]] += v;
            }
            // Up to triangles: p_next(t) = sum_{e subset t} q(e) * (w(t) / w(e))
            let mut pn = vec![0.0; m_t];
            for (ti, &(tri, w)) in self.triangles.iter().enumerate() {
                let e0 = edge_idx[&(tri[0], tri[1])];
                let e1 = edge_idx[&(tri[0], tri[2])];
                let e2 = edge_idx[&(tri[1], tri[2])];
                pn[ti] = w * (q[e0] / edge_w[e0] + q[e1] / edge_w[e1] + q[e2] / edge_w[e2]);
            }
            pn
        };
        let mut tv_t10 = 0.0;
        let mut tv_t20 = 0.0;
        for step in 1..=20 {
            p_tri = step_tri_du(&p_tri);
            let tv: f64 = 0.5
                * p_tri
                    .iter()
                    .zip(pi_tri.iter())
                    .map(|(a, b)| (a - b).abs())
                    .sum::<f64>();
            if step == 10 {
                tv_t10 = tv;
            }
            if step == 20 {
                tv_t20 = tv;
            }
        }

        // Exact TV distance of 1D skeleton walk starting from vertex 0
        let mut p_v = vec![0.0; n];
        p_v[0] = 1.0;
        let pi_v: Vec<f64> = vert_w.iter().map(|&w| w / (6.0 * total_w)).collect();
        for _ in 0..20 {
            let mut pn = vec![0.0; n];
            for i in 0..n {
                if vert_w[i] > 1e-15 {
                    for j in 0..n {
                        let w = skel_adj[i * n + j];
                        if w > 0.0 {
                            pn[j] += p_v[i] * (w / vert_w[i]);
                        }
                    }
                }
            }
            p_v = pn;
        }
        let tv_t20_1d: f64 = 0.5
            * p_v
                .iter()
                .zip(pi_v.iter())
                .map(|(a, b)| (a - b).abs())
                .sum::<f64>();

        let oppenheim_bound = if max_link_lam2 < 0.5 {
            max_link_lam2 / (1.0 - max_link_lam2)
        } else {
            f64::INFINITY
        };

        HdxSpectralReport {
            name: name.to_string(),
            n_verts: n,
            n_edges: m_e,
            n_tris: m_t,
            max_link_lam2,
            max_link_two_sided,
            global_skel_lam2,
            oppenheim_bound,
            edge_du_lam2,
            edge_nr_up_lam2,
            tri_du_lam2,
            tri_2step_lam2,
            ko_half_plus_gamma: 0.5 + max_link_lam2,
            ko_tri_bound: (2.0 / 3.0) + (2.0 / 3.0) * max_link_lam2,
            garland_loc_err,
            isospectral_err,
            tv_t10_tri_du: tv_t10,
            tv_t20_tri_du: tv_t20,
            tv_t20_1d_walk: tv_t20_1d,
        }
    }
}

/// Complete 2-complex K_n^{(2)}
fn build_complete_2complex(n: usize) -> Weighted2Complex {
    let mut tris = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            for k in (j + 1)..n {
                tris.push(([i, j, k], 1.0));
            }
        }
    }
    Weighted2Complex { n_verts: n, triangles: tris }
}

/// Complete k-partite 2-complex K_{r,...,r}^{(2)} (k parts of size r)
fn build_complete_kpartite_2complex(k: usize, r: usize) -> Weighted2Complex {
    let n = k * r;
    let mut tris = Vec::new();
    for i in 0..n {
        let pi = i / r;
        for j in (i + 1)..n {
            let pj = j / r;
            if pj == pi { continue; }
            for l in (j + 1)..n {
                let pl = l / r;
                if pl == pi || pl == pj { continue; }
                tris.push(([i, j, l], 1.0));
            }
        }
    }
    Weighted2Complex { n_verts: n, triangles: tris }
}

/// Paley 2-complex P^{(2)}(p) for prime p = 1 mod 4:
/// Triangles {u, v, w} where u-v, u-w, v-w are all quadratic residues mod p.
fn build_paley_2complex(p: usize) -> Weighted2Complex {
    let mut is_qr = vec![false; p];
    for x in 1..p {
        is_qr[(x * x) % p] = true;
    }
    let mut tris = Vec::new();
    for i in 0..p {
        for j in (i + 1)..p {
            if !is_qr[(j + p - i) % p] { continue; }
            for k in (j + 1)..p {
                if is_qr[(k + p - i) % p] && is_qr[(k + p - j) % p] {
                    tris.push(([i, j, k], 1.0));
                }
            }
        }
    }
    Weighted2Complex { n_verts: p, triangles: tris }
}

/// Two-cluster parametric weighted 2-complex K_{m,m}^{(2)}(alpha):
/// Intra-cluster triangles have weight 1.0; cross-cluster triangles have weight alpha > 0.
/// Continuously sweeps link gamma across the exact Oppenheim pole gamma = 1/2!
fn build_two_cluster_parametric(m: usize, alpha: f64) -> Weighted2Complex {
    let n = 2 * m;
    let mut tris = Vec::new();
    for i in 0..n {
        let ci = i / m;
        for j in (i + 1)..n {
            let cj = j / m;
            for k in (j + 1)..n {
                let ck = k / m;
                let w = if ci == cj && cj == ck { 1.0 } else { alpha };
                tris.push(([i, j, k], w));
            }
        }
    }
    Weighted2Complex { n_verts: n, triangles: tris }
}

/// Bottleneck triangulated ring/cylinder of L segments (each segment is a K_3 triangle ring -> 3*L vertices)
/// Poorly-linked 2-complex whose vertex links are short paths/cycles with gamma >= 1/2!
fn build_triangulated_cylinder(rings: usize) -> Weighted2Complex {
    // 2 vertices per ring on a triangulated Möbius/cylinder strip of length L:
    // vertices 0..2L: top i, bottom i+L. Each quad split into 2 triangles.
    let n = 2 * rings;
    let mut tris = Vec::new();
    for i in 0..rings {
        let i1 = (i + 1) % rings;
        let t0 = i;
        let t1 = i1;
        let b0 = rings + i;
        let b1 = rings + i1;
        let mut tri1 = [t0, t1, b0];
        tri1.sort();
        tris.push((tri1, 1.0));
        let mut tri2 = [t1, b0, b1];
        tri2.sort();
        tris.push((tri2, 1.0));
    }
    Weighted2Complex { n_verts: n, triangles: tris }
}

fn print_report(r: &HdxSpectralReport) {
    println!(
        "{:<24} | V={:2} E={:3} T={:4} | gam={:+.4} |2s|={:.4} | skel={:+.4} (Opp={:.4}) | Edu={:.4} M1+={:+.4} (KO={:.4}) | P2du={:.4} (b={:.4}) | P202={:.4} | GarErr={:.1e} IsoErr={:.1e} | TV20(du)={:.4} TV20(1d)={:.4}",
        r.name, r.n_verts, r.n_edges, r.n_tris,
        r.max_link_lam2, r.max_link_two_sided,
        r.global_skel_lam2, r.oppenheim_bound,
        r.edge_du_lam2, r.edge_nr_up_lam2, r.ko_half_plus_gamma,
        r.tri_du_lam2, r.ko_tri_bound,
        r.tri_2step_lam2,
        r.garland_loc_err, r.isospectral_err,
        r.tv_t20_tri_du, r.tv_t20_1d_walk
    );
}

/// Two K_m^{(2)} cliques bridged by a single shared triangle (gamma > 1/2 bottleneck!)
fn build_bridged_cliques(m: usize) -> Weighted2Complex {
    let n = 2 * m;
    let mut tris = Vec::new();
    for c in 0..2 {
        let base = c * m;
        for i in 0..m {
            for j in (i + 1)..m {
                for k in (j + 1)..m {
                    tris.push(([base + i, base + j, base + k], 1.0));
                }
            }
        }
    }
    // Single bridge connecting (m-2, m-1) in cluster 0 with m in cluster 1, and (m-1) with (m, m+1)
    tris.push(([m - 2, m - 1, m], 1.0));
    tris.push(([m - 1, m, m + 1], 1.0));
    Weighted2Complex { n_verts: n, triangles: tris }
}

fn main() {
    println!("=== STAGE 1: EXACT HDX / GARLAND / OPPENHEIM / DOWN-UP ORACLE ===");

    let complexes = vec![
        ("K_8^{(2)} complete", build_complete_2complex(8)),
        ("K_12^{(2)} complete", build_complete_2complex(12)),
        ("K_{3,3,3,3,3}^{(2)}", build_complete_kpartite_2complex(5, 3)),
        ("K_{3,3,3,3}^{(2)}", build_complete_kpartite_2complex(4, 3)),
        ("Paley P^{(2)}(13)", build_paley_2complex(13)),
        ("Paley P^{(2)}(17)", build_paley_2complex(17)),
        ("Paley P^{(2)}(29)", build_paley_2complex(29)),
        ("BridgedCliques(m=6)", build_bridged_cliques(6)),
        ("BridgedCliques(m=8)", build_bridged_cliques(8)),
        ("Cylinder(L=8)", build_triangulated_cylinder(8)),
        ("Cylinder(L=12)", build_triangulated_cylinder(12)),
        ("TwoCluster(6, a=0.50)", build_two_cluster_parametric(6, 0.50)),
        ("TwoCluster(6, a=0.20)", build_two_cluster_parametric(6, 0.20)),
        ("TwoCluster(6, a=0.10)", build_two_cluster_parametric(6, 0.10)),
        ("TwoCluster(6, a=0.04)", build_two_cluster_parametric(6, 0.04)),
        ("TwoCluster(6, a=0.01)", build_two_cluster_parametric(6, 0.01)),
    ];

    for (name, cx) in &complexes {
        let rep = cx.analyze(name);
        print_report(&rep);
    }

    println!("\n=== SWEEP ACROSS OPPENHEIM POLE gamma = 1/2 (TwoCluster m=6) ===");
    for &alpha in &[0.80, 0.50, 0.30, 0.20, 0.14, 0.11, 0.09, 0.07, 0.05, 0.03, 0.015, 0.005] {
        let cx = build_two_cluster_parametric(6, alpha);
        let r = cx.analyze(&format!("TC6(a={:.3})", alpha));
        println!(
            "alpha={:.3} | link_gam={:.6} | skel_lam2={:.6} | opp_bound={:.6} | M1+={:.6} | P2du={:.6} | TV10={:.6} | TV20={:.6}",
            alpha, r.max_link_lam2, r.global_skel_lam2, r.oppenheim_bound, r.edge_nr_up_lam2, r.tri_du_lam2, r.tv_t10_tri_du, r.tv_t20_tri_du
        );
    }
}
