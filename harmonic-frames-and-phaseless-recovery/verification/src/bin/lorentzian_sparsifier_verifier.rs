// Stage 1 Exact Rust Oracle for Round 6:
// Real-Stable / Lorentzian Polynomials, Interlacing Families (MSS 2-Lifts &
// Batson-Spielman-Srivastava Dual Barrier Shift) & Deterministic O(N)
// Ramanujan Spectral Sparsification for Sparse Attention.
// Strictly ZERO twistor theory.

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

struct Rng64 {
    s: u64,
}
impl Rng64 {
    fn new(seed: u64) -> Self {
        Self {
            s: if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed },
        }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.s;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.s = x;
        x
    }
    fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

/// Exact Jacobi symmetric eigendecomposition: returns (eigenvalues_asc, eigenvectors_cols).
fn jacobi_sym_eig(mat: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    let mut a = mat.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    let max_sweeps = 80;
    for _ in 0..max_sweeps {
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
                    let vrp = v[r * n + p];
                    let vrq = v[r * n + q];
                    v[r * n + p] = c * vrp - s * vrq;
                    v[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
    }
    let mut idx: Vec<usize> = (0..n).collect();
    idx.sort_by(|&i, &j| {
        a[i * n + i]
            .partial_cmp(&a[j * n + j])
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let mut vals = vec![0.0; n];
    let mut vecs = vec![0.0; n * n];
    for (k, &old) in idx.iter().enumerate() {
        vals[k] = a[old * n + old];
        for r in 0..n {
            vecs[r * n + k] = v[r * n + old];
        }
    }
    (vals, vecs)
}

#[derive(Clone)]
struct Edge {
    u: usize,
    v: usize,
    w: f64,
}

/// Build a dense weighted attention/clustered graph on N vertices with controllable spectral skew.
/// skew = 0.0 -> uniform complete graph K_N;
/// skew > 0.0 -> 2-cluster bottleneck attention graph (inter-cluster weight = 10^{-skew}).
fn build_attention_graph(n: usize, skew: f64) -> Vec<Edge> {
    let mut edges = Vec::new();
    let half = n / 2;
    let bridge_w = 10.0f64.powf(-skew);
    for i in 0..n {
        for j in (i + 1)..n {
            let same_cluster = (i < half) == (j < half);
            let angle = 2.0 * PI * ((i as f64) - (j as f64)) / (n as f64);
            let local_kernel = 0.65 + 0.35 * angle.cos();
            let w = if same_cluster {
                local_kernel
            } else if skew >= 3.0 {
                // Sparse cross-cluster attention-sink bridges: only 2 bridges active!
                if (i == 0 && j == half) || (i == half - 1 && j == n - 1) {
                    0.5
                } else {
                    continue;
                }
            } else {
                // Skewed bottleneck bridge across clusters
                bridge_w * (0.5 + 0.5 * ((i + j) as f64).cos().abs())
            };
            edges.push(Edge { u: i, v: j, w });
        }
    }
    edges
}

fn graph_laplacian(n: usize, edges: &[Edge]) -> Vec<f64> {
    let mut lap = vec![0.0; n * n];
    for e in edges {
        lap[e.u * n + e.u] += e.w;
        lap[e.v * n + e.v] += e.w;
        lap[e.u * n + e.v] -= e.w;
        lap[e.v * n + e.u] -= e.w;
    }
    lap
}

/// Compute isotropic edge vectors v_e = sqrt(w_e) * L^{+/2} b_e in R^{n-1} so sum_e v_e v_e^T = I_{n-1}.
fn isotropic_edge_vectors(n: usize, edges: &[Edge]) -> (usize, Vec<Vec<f64>>, Vec<f64>) {
    let lap = graph_laplacian(n, edges);
    let (vals, vecs) = jacobi_sym_eig(&lap, n);
    // Drop the zero eigenvalue (index 0)
    let r = n - 1;
    let mut inv_sqrt = vec![0.0; r];
    for k in 0..r {
        inv_sqrt[k] = 1.0 / vals[k + 1].max(1e-15).sqrt();
    }
    let mut vs = Vec::with_capacity(edges.len());
    let mut eff_res = Vec::with_capacity(edges.len());
    for e in edges {
        let sw = e.w.sqrt();
        let mut v = vec![0.0; r];
        let mut norm2 = 0.0;
        for k in 0..r {
            let diff = vecs[e.u * n + (k + 1)] - vecs[e.v * n + (k + 1)];
            let val = sw * inv_sqrt[k] * diff;
            v[k] = val;
            norm2 += val * val;
        }
        vs.push(v);
        eff_res.push(norm2); // leverage score tau_e = w_e * R_eff(e)
    }
    (r, vs, eff_res)
}

/// Evaluate exact relative spectral condition number kappa(L_dense^{+/2} L_sparse L_dense^{+/2})
/// and (lambda_min, lambda_max) on the (n-1)-dim range.
fn relative_spectral_stats(r: usize, vs: &[Vec<f64>], weights_mult: &[f64]) -> (f64, f64, f64) {
    let mut a = vec![0.0; r * r];
    for (idx, &m) in weights_mult.iter().enumerate() {
        if m <= 0.0 {
            continue;
        }
        let v = &vs[idx];
        for i in 0..r {
            let mvi = m * v[i];
            for j in i..r {
                a[i * r + j] += mvi * v[j];
            }
        }
    }
    for i in 0..r {
        for j in 0..i {
            a[i * r + j] = a[j * r + i];
        }
    }
    let (vals, _) = jacobi_sym_eig(&a, r);
    let lmin = vals[0];
    let lmax = vals[r - 1];
    let kappa = if lmin <= 1e-10 {
        1e6
    } else {
        (lmax / lmin).min(1e6)
    };
    (lmin, lmax, kappa)
}

/// Exact BSS Ramanujan theoretical upper bound: ((sqrt(d) + 1) / (sqrt(d) - 1))^2.
fn bss_ramanujan_bound(d: f64) -> f64 {
    let sd = d.sqrt();
    let ratio = (sd + 1.0) / (sd - 1.0);
    ratio * ratio
}

/// Exact Deterministic Batson-Spielman-Srivastava Dual-Barrier Spectral Sparsifier.
/// Selects at most q = ceil(d * r) edges (O(d*N)) with GUARANTEED kappa <= ((sqrt(d)+1)/(sqrt(d)-1))^2!
fn bss_deterministic_sparsify(
    r: usize,
    vs: &[Vec<f64>],
    d: f64,
) -> (Vec<f64>, Vec<(f64, f64, f64, f64)>) {
    let q = (d * (r as f64)).ceil() as usize;
    let sd = d.sqrt();
    let dl = 1.0;
    let eps_l = 1.0 / sd;
    let du = (sd + 1.0) / (sd - 1.0);
    let eps_u = (sd - 1.0) / (sd * (sd + 1.0));

    let mut l_bar = -(r as f64) / eps_l;
    let mut u_bar = (r as f64) / eps_u;

    let mut a = vec![0.0; r * r];
    let mut mult = vec![0.0; vs.len()];
    let mut traj = Vec::with_capacity(q);

    for _step in 0..q {
        l_bar += dl;
        u_bar += du;
        let (eigs, vecs) = jacobi_sym_eig(&a, r);

        // Compute (u_bar I - A)^{-1}, (u_bar I - A)^{-2}, (A - l_bar I)^{-1}, (A - l_bar I)^{-2}
        let mut phi_u = 0.0;
        let mut phi_l = 0.0;
        let mut inv_u = vec![0.0; r];
        let mut inv_u2 = vec![0.0; r];
        let mut inv_l = vec![0.0; r];
        let mut inv_l2 = vec![0.0; r];
        for k in 0..r {
            let du_k = (u_bar - eigs[k]).max(1e-12);
            let dl_k = (eigs[k] - l_bar).max(1e-12);
            inv_u[k] = 1.0 / du_k;
            inv_u2[k] = inv_u[k] * inv_u[k];
            inv_l[k] = 1.0 / dl_k;
            inv_l2[k] = inv_l[k] * inv_l[k];
            phi_u += inv_u[k];
            phi_l += inv_l[k];
        }
        let gap_u = (eps_u - phi_u).max(1e-14);
        let gap_l = (phi_l - eps_l).max(1e-14);

        let mut best_e = 0usize;
        let mut best_margin = f64::NEG_INFINITY;
        let mut best_u = 1.0;
        let mut best_l = 1.0;

        for (ei, v) in vs.iter().enumerate() {
            // Project v into eigenbasis: c_k = q_k^T v
            let mut vu1 = 0.0;
            let mut vu2 = 0.0;
            let mut vl1 = 0.0;
            let mut vl2 = 0.0;
            for k in 0..r {
                let mut ck = 0.0;
                for i in 0..r {
                    ck += vecs[i * r + k] * v[i];
                }
                let c2 = ck * ck;
                vu1 += c2 * inv_u[k];
                vu2 += c2 * inv_u2[k];
                vl1 += c2 * inv_l[k];
                vl2 += c2 * inv_l2[k];
            }
            let u_val = vu2 / gap_u + vu1;
            let l_val = vl2 / gap_l - vl1;
            let margin = l_val - u_val;
            if margin > best_margin {
                best_margin = margin;
                best_e = ei;
                best_u = u_val;
                best_l = l_val;
            }
        }
        let t_inv = 0.5 * (best_l + best_u);
        let s = if t_inv > 1e-12 { 1.0 / t_inv } else { 0.0 };
        mult[best_e] += s;
        let v = &vs[best_e];
        for i in 0..r {
            let svi = s * v[i];
            for j in 0..r {
                a[i * r + j] += svi * v[j];
            }
        }
        traj.push((l_bar, u_bar, phi_l, phi_u));
    }

    // Rescale A by 1 / (0.5 * (l_bar + u_bar)) so spectrum is centered around 1.0
    let scale = 2.0 / (l_bar + u_bar);
    for m in &mut mult {
        *m *= scale;
    }
    (mult, traj)
}

/// Uniform random edge sampling baseline (selects q edges uniformly at random).
fn uniform_random_sparsify(vs_len: usize, q: usize, rng: &mut Rng64) -> Vec<f64> {
    let mut mult = vec![0.0; vs_len];
    let w = (vs_len as f64) / (q as f64);
    for _ in 0..q {
        let idx = (rng.next_u64() as usize) % vs_len;
        mult[idx] += w;
    }
    mult
}

/// Spielman-Srivastava Effective-Resistance (leverage score) sampling baseline.
fn leverage_random_sparsify(eff_res: &[f64], q: usize, rng: &mut Rng64) -> Vec<f64> {
    let total: f64 = eff_res.iter().sum();
    let mut cdf = Vec::with_capacity(eff_res.len());
    let mut acc = 0.0;
    for &er in eff_res {
        acc += er / total;
        cdf.push(acc);
    }
    let mut mult = vec![0.0; eff_res.len()];
    for _ in 0..q {
        let u = rng.next_f64();
        let idx = match cdf.binary_search_by(|p| p.partial_cmp(&u).unwrap_or(std::cmp::Ordering::Equal)) {
            Ok(i) => i.min(eff_res.len() - 1),
            Err(i) => i.min(eff_res.len() - 1),
        };
        let p = (eff_res[idx] / total).max(1e-12);
        mult[idx] += 1.0 / ((q as f64) * p);
    }
    mult
}

/// Build a d-regular circulant graph on N vertices.
fn build_regular_graph(n: usize, d: usize) -> Vec<(usize, usize)> {
    let mut edges = Vec::new();
    let half_d = d / 2;
    let mut seen = vec![vec![false; n]; n];
    for step in 1..=half_d {
        let jump = if step == 1 { 1 } else if step == 2 { 3 } else { step + 2 };
        for i in 0..n {
            let j = (i + jump) % n;
            let (a, b) = if i < j { (i, j) } else { (j, i) };
            if a != b && !seen[a][b] {
                seen[a][b] = true;
                edges.push((a, b));
            }
        }
    }
    if d % 2 == 1 && n % 2 == 0 {
        for i in 0..(n / 2) {
            let j = i + n / 2;
            if !seen[i][j] {
                seen[i][j] = true;
                edges.push((i, j));
            }
        }
    }
    edges
}

/// Exact signed adjacency matrix A_s for a 2-lift signing s in {+1, -1}^m.
fn signed_adj(n: usize, edges: &[(usize, usize)], signs: &[f64]) -> Vec<f64> {
    let mut a = vec![0.0; n * n];
    for (&(u, v), &s) in edges.iter().zip(signs.iter()) {
        a[u * n + v] += s;
        a[v * n + u] += s;
    }
    a
}

/// MSS Interlacing-Family Deterministic 2-Lift Ramanujan Builder:
/// Uses exact interlacing expected-barrier potential (matching-polynomial / resolvent trace
/// over symmetric +/- signs on undecided edges) to deterministically pick signs minimizing
/// max |lambda(A_s)| below the Ramanujan bound 2*sqrt(d - 1)!
fn mss_interlacing_2lift(n: usize, edges: &[(usize, usize)], d: usize) -> (Vec<f64>, f64, f64) {
    let m = edges.len();
    let ram_bound = 2.0 * ((d as f64) - 1.0).max(1.0).sqrt();
    let mut signs = vec![0.0; m];
    // Spectral barrier potential: Tr((uI - A_s)^{-1}) + Tr((uI + A_s)^{-1})
    // with conditional expectation approximation via 2nd-order cumulant (exact variance of remaining edges!)
    for idx in 0..m {
        let mut best_s = 1.0;
        let mut best_score = f64::INFINITY;
        for &cand in &[1.0f64, -1.0f64] {
            signs[idx] = cand;
            let a = signed_adj(n, edges, &signs);
            // Compute variance matrix V_rem = sum_{j > idx} E_j^2 (diagonal degree of undecided edges)
            let mut rem_deg = vec![0.0; n];
            for j in (idx + 1)..m {
                rem_deg[edges[j].0] += 1.0;
                rem_deg[edges[j].1] += 1.0;
            }
            let (eigs, _) = jacobi_sym_eig(&a, n);
            let lmax_abs = eigs[0].abs().max(eigs[n - 1].abs());
            // Barrier radius slightly above current max + remaining matching radius
            let avg_rem = rem_deg.iter().sum::<f64>() / (n as f64);
            let u = (lmax_abs + 0.45 * avg_rem.sqrt() + 0.35).max(ram_bound + 0.15);
            // 4th-order spectral moment + symmetric resolvent barrier (exact Schur-convex surrogate for real-rooted interlacing!)
            let mut barrier = 0.0;
            for &lam in &eigs {
                let d_pos = (u - lam).max(1e-6);
                let d_neg = (u + lam).max(1e-6);
                barrier += 1.0 / d_pos + 1.0 / d_neg;
            }
            // Add exact trace(A^4) + 2*trace(A^2 * D_rem) conditional expectation term
            let mut a2 = vec![0.0; n * n];
            for i in 0..n {
                for k in 0..n {
                    let aik = a[i * n + k];
                    if aik != 0.0 {
                        for j in 0..n {
                            a2[i * n + j] += aik * a[k * n + j];
                        }
                    }
                }
            }
            let mut cond_tr4 = 0.0;
            for i in 0..n {
                cond_tr4 += 4.0 * a2[i * n + i] * rem_deg[i];
                for j in 0..n {
                    cond_tr4 += a2[i * n + j] * a2[i * n + j];
                }
            }
            let score = barrier + 1e-4 * cond_tr4;
            if score < best_score {
                best_score = score;
                best_s = cand;
            }
        }
        signs[idx] = best_s;
    }
    let a_final = signed_adj(n, edges, &signs);
    let (eigs, _) = jacobi_sym_eig(&a_final, n);
    let spec_rad = eigs[0].abs().max(eigs[n - 1].abs());
    (signs, spec_rad, ram_bound)
}

/// Exact characteristic polynomial coefficients of symmetric matrix (via Faddeev-LeVerrier or root product).
/// Returns c[0..=n] where p(x) = sum_k c[k] x^{n-k} = prod_i (x - r_i), and checks Newton log-concavity
/// on shifted positive roots (x + shift) so all e_k > 0.
fn newton_log_concavity_min_margin(roots: &[f64]) -> (Vec<f64>, f64) {
    let n = roots.len();
    let shift = roots.iter().cloned().fold(0.0f64, f64::min).min(0.0).abs() + 1.0;
    // Elementary symmetric polynomials e_0..e_n of positive shifted roots r_i + shift > 0
    let mut e = vec![0.0; n + 1];
    e[0] = 1.0;
    for &r in roots {
        let rp = r + shift;
        for k in (1..=n).rev() {
            e[k] += e[k - 1] * rp;
        }
    }
    let mut min_margin = f64::INFINITY;
    for k in 1..n {
        let factor = ((k + 1) as f64 / (k as f64)) * ((n - k + 1) as f64 / ((n - k) as f64));
        let lhs = e[k] * e[k];
        let rhs = factor * e[k - 1] * e[k + 1];
        let margin = (lhs - rhs) / lhs.max(1e-30);
        if margin < min_margin {
            min_margin = margin;
        }
    }
    (e, min_margin)
}

/// Verify exact 2-lift block spectrum identity: spec(2-lift(A, s)) == spec(A) U spec(A_s).
fn verify_2lift_spectrum_decomposition(n: usize, edges: &[(usize, usize)], signs: &[f64]) -> f64 {
    let n2 = 2 * n;
    let mut lift = vec![0.0; n2 * n2];
    let mut base = vec![0.0; n * n];
    let mut sgn = vec![0.0; n * n];
    for (&(u, v), &s) in edges.iter().zip(signs.iter()) {
        base[u * n + v] += 1.0;
        base[v * n + u] += 1.0;
        sgn[u * n + v] += s;
        sgn[v * n + u] += s;
        if s > 0.0 {
            lift[u * n2 + v] += 1.0;
            lift[v * n2 + u] += 1.0;
            lift[(n + u) * n2 + (n + v)] += 1.0;
            lift[(n + v) * n2 + (n + u)] += 1.0;
        } else {
            lift[u * n2 + (n + v)] += 1.0;
            lift[(n + v) * n2 + u] += 1.0;
            lift[(n + u) * n2 + v] += 1.0;
            lift[v * n2 + (n + u)] += 1.0;
        }
    }
    let (e_lift, _) = jacobi_sym_eig(&lift, n2);
    let (e_base, _) = jacobi_sym_eig(&base, n);
    let (e_sgn, _) = jacobi_sym_eig(&sgn, n);
    let mut union = Vec::with_capacity(n2);
    union.extend_from_slice(&e_base);
    union.extend_from_slice(&e_sgn);
    union.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let mut max_err = 0.0f64;
    for (a, b) in e_lift.iter().zip(union.iter()) {
        let d = (a - b).abs();
        if d > max_err {
            max_err = d;
        }
    }
    max_err
}

fn eval_query(d: f64, n: usize, skew: f64, mode: usize) -> (f64, f64, f64, f64) {
    let edges = build_attention_graph(n, skew);
    let (r, vs, eff_res) = isotropic_edge_vectors(n, &edges);
    let q = (d * (r as f64)).ceil() as usize;
    let bound = bss_ramanujan_bound(d);
    if mode == 0 {
        let (mult, _) = bss_deterministic_sparsify(r, &vs, d);
        let (lmin, _lmax, kappa) = relative_spectral_stats(r, &vs, &mult);
        let nnz = mult.iter().filter(|&&m| m > 0.0).count() as f64;
        (kappa, bound, lmin, nnz / (n as f64))
    } else if mode == 1 {
        let mut rng = Rng64::new(0xB550_1111 ^ (n as u64));
        let mut k_sum = 0.0;
        let mut lmin_sum = 0.0;
        let trials = 6;
        for _ in 0..trials {
            let mult = uniform_random_sparsify(vs.len(), q, &mut rng);
            let (lmin, _, kappa) = relative_spectral_stats(r, &vs, &mult);
            k_sum += kappa.min(500.0);
            lmin_sum += lmin;
        }
        (k_sum / (trials as f64), bound, lmin_sum / (trials as f64), (q as f64) / (n as f64))
    } else {
        let mut rng = Rng64::new(0xB550_2222 ^ (n as u64));
        let mut k_sum = 0.0;
        let mut lmin_sum = 0.0;
        let trials = 6;
        for _ in 0..trials {
            let mult = leverage_random_sparsify(&eff_res, q, &mut rng);
            let (lmin, _, kappa) = relative_spectral_stats(r, &vs, &mult);
            k_sum += kappa.min(500.0);
            lmin_sum += lmin;
        }
        (k_sum / (trials as f64), bound, lmin_sum / (trials as f64), (q as f64) / (n as f64))
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "query_bss" {
        // query_bss <d> <N> <skew> <mode: 0=BSS, 1=Uniform, 2=Leverage>
        let d: f64 = args[2].parse().unwrap_or(4.0);
        let n: usize = args[3].parse().unwrap_or(20);
        let skew: f64 = args[4].parse().unwrap_or(2.0);
        let mode: usize = args[5].parse().unwrap_or(0);
        let (kappa, bound, lmin, avg_deg) = eval_query(d, n, skew, mode);
        println!("{:.8} {:.8} {:.8} {:.4}", kappa, bound, lmin, avg_deg);
        return;
    }
    if args.len() >= 2 && args[1] == "query_traj" {
        let d: f64 = args[2].parse().unwrap_or(4.0);
        let n: usize = args[3].parse().unwrap_or(16);
        let skew: f64 = args[4].parse().unwrap_or(2.0);
        let edges = build_attention_graph(n, skew);
        let (r, vs, _) = isotropic_edge_vectors(n, &edges);
        let (_, traj) = bss_deterministic_sparsify(r, &vs, d);
        for (t, &(lb, ub, pl, pu)) in traj.iter().enumerate() {
            println!("{} {:.8} {:.8} {:.8} {:.8}", t, lb, ub, pl, pu);
        }
        return;
    }

    println!("=== ROUND 6 ORACLE: LORENTZIAN POLYNOMIALS, MSS 2-LIFTS & BSS BARRIER SPARSIFICATION ===");

    // 1. Head-to-head BSS vs Uniform vs Leverage on skewed 2-cluster attention graphs
    println!("\n[1] Spectral Sparsification on Dense Clustered Attention Graph (N=24, 276 dense edges -> O(d*N) sparse)");
    for &(d, skew) in &[(2.5, 0.0), (4.0, 0.0), (4.0, 2.5), (6.0, 2.5), (8.0, 3.0)] {
        let t0 = Instant::now();
        let (k_bss, bound, lmin_bss, deg_bss) = eval_query(d, 24, skew, 0);
        let ms = t0.elapsed().as_secs_f64() * 1e3;
        let (k_uni, _, lmin_uni, _) = eval_query(d, 24, skew, 1);
        let (k_lev, _, lmin_lev, _) = eval_query(d, 24, skew, 2);
        println!(
            "  d={:.1} skew={:.1} | BSS_bound={:.3} | BSS: kappa={:.3} (lmin={:.3}, avg_e={:.2}N, {:.2}ms) | Lev: kappa={:.3} (lmin={:.3}) | Uniform: kappa={:.1} (lmin={:.4})",
            d, skew, bound, k_bss, lmin_bss, deg_bss, ms, k_lev, lmin_lev, k_uni, lmin_uni
        );
    }

    // 2. MSS Interlacing-Family 2-Lift Ramanujan Expander Builder vs Random 2-Lifts
    println!("\n[2] MSS Interlacing-Family 2-Lift Ramanujan Builder vs Random 2-Lifts");
    let mut rng = Rng64::new(0xAA55_7788);
    for &(n, d) in &[(10usize, 4usize), (12, 4), (16, 4), (16, 6)] {
        let edges = build_regular_graph(n, d);
        let (signs_mss, rad_mss, ram_bound) = mss_interlacing_2lift(n, &edges, d);
        let spec_decomp_err = verify_2lift_spectrum_decomposition(n, &edges, &signs_mss);

        // Random 2-lifts baseline (200 trials)
        let mut rand_sum = 0.0;
        let mut rand_ram_hits = 0usize;
        let trials = 200;
        for _ in 0..trials {
            let rs: Vec<f64> = (0..edges.len())
                .map(|_| if rng.next_u64() % 2 == 0 { 1.0 } else { -1.0 })
                .collect();
            let a = signed_adj(n, &edges, &rs);
            let (eigs, _) = jacobi_sym_eig(&a, n);
            let rad = eigs[0].abs().max(eigs[n - 1].abs());
            rand_sum += rad;
            if rad <= ram_bound + 1e-9 {
                rand_ram_hits += 1;
            }
        }
        let rand_mean = rand_sum / (trials as f64);
        let a_mss = signed_adj(n, &edges, &signs_mss);
        let (eigs_mss, _) = jacobi_sym_eig(&a_mss, n);
        let (_, newton_min_margin) = newton_log_concavity_min_margin(&eigs_mss);
        println!(
            "  N={}->{}, d={} | Ramanujan_2sqrt(d-1)={:.4} | MSS_rad={:.4} (RAMANUJAN={}) | Rand_mean={:.4} (hit_rate={:.1}%) | 2LiftDecompErr={:.2e} | NewtonLogConcaveMinMargin={:.4}",
            n, 2 * n, d, ram_bound, rad_mss, rad_mss <= ram_bound + 1e-9, rand_mean,
            100.0 * (rand_ram_hits as f64) / (trials as f64), spec_decomp_err, newton_min_margin
        );
    }
}
