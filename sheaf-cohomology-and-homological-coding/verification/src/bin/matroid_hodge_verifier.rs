// Round 2 Stage 1: Exact Blind Rust Oracle for Combinatorial Hodge Theory of Matroids,
// Hodge-Riemann Signature (1, n-1), Mason's Ultra-Log-Concavity (ULC),
// Rayleigh Negative Correlation, and ALOV Basis-Exchange Down-Up Sampling.
// STRICTLY ZERO TWISTOR THEORY. Pure Rust std only.

use std::collections::BTreeMap;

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
    eigs.sort_by(|x, y| y.total_cmp(x));
    eigs
}

#[derive(Clone, Debug)]
struct WeightedBasisComplex {
    n_ground: usize,
    rank: usize,
    /// Each basis is a bitmask of popcount == rank, paired with positive weight.
    bases: Vec<(u32, f64)>,
}

#[derive(Debug)]
struct MatroidHodgeReport {
    name: String,
    n_ground: usize,
    rank: usize,
    n_bases: usize,
    exchange_axiom_ok: bool,
    max_link_hessian_lam2: f64,
    lorentzian_signature_ok: bool,
    mason_ulc_min_ratio: f64, // min_k I_k^2 / (((k+1)/k) * ((n-k+1)/(n-k)) * I_{k-1} * I_{k+1})
    max_pairwise_cov: f64,    // max_{i != j} Cov(X_i, X_j) (<= 0 iff Rayleigh!)
    alov_du_lam2: f64,
    alov_bound: f64,          // 1 - 1/r
    tv20_alov_du: f64,
    tv20_naive_metropolis: f64,
}

impl WeightedBasisComplex {
    /// Verify the matroid basis-exchange axiom on the support.
    fn check_exchange_axiom(&self) -> bool {
        let bs: Vec<u32> = self.bases.iter().map(|&(m, _)| m).collect();
        let set: std::collections::BTreeSet<u32> = bs.iter().copied().collect();
        for &b1 in &bs {
            for &b2 in &bs {
                let diff12 = b1 & !b2;
                let diff21 = b2 & !b1;
                let mut m1 = diff12;
                while m1 != 0 {
                    let i = m1.trailing_zeros();
                    m1 &= m1 - 1;
                    let mut found = false;
                    let mut m2 = diff21;
                    while m2 != 0 {
                        let j = m2.trailing_zeros();
                        m2 &= m2 - 1;
                        let cand = (b1 & !(1u32 << i)) | (1u32 << j);
                        if set.contains(&cand) {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Count independent sets I_k (downward closure of bases, plus optional isolated singletons).
    fn independent_set_counts(&self, extra_singletons: usize) -> Vec<usize> {
        let mut counts = vec![0usize; self.rank + 1];
        let mut subsets: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        for &(b, _) in &self.bases {
            // Enumerate all submasks of b
            let mut s = b;
            loop {
                subsets.insert(s);
                if s == 0 {
                    break;
                }
                s = (s - 1) & b;
            }
        }
        for s in subsets {
            let k = s.count_ones() as usize;
            if k <= self.rank {
                counts[k] += 1;
            }
        }
        counts[1] += extra_singletons;
        counts
    }

    fn analyze(&self, name: &str, extra_singletons: usize) -> MatroidHodgeReport {
        let n = self.n_ground + extra_singletons;
        let r = self.rank;
        let m_b = self.bases.len();
        let total_w: f64 = self.bases.iter().map(|&(_, w)| w).sum();

        // 1. Exchange axiom (if extra_singletons > 0, clearly non-matroidal if r >= 2)
        let exchange_axiom_ok = extra_singletons == 0 && self.check_exchange_axiom();

        // 2. Hodge-Riemann Hessian signature (1, m-1) across ALL (r-2)-contraction links
        // Group bases by all (r-2)-subsets S contained in B
        let mut links: BTreeMap<u32, Vec<(usize, usize, f64)>> = BTreeMap::new();
        for &(b, w) in &self.bases {
            let mut elems = Vec::with_capacity(r);
            for i in 0..self.n_ground {
                if (b >> i) & 1 == 1 {
                    elems.push(i);
                }
            }
            for a_idx in 0..r {
                for b_idx in (a_idx + 1)..r {
                    let u = elems[a_idx];
                    let v = elems[b_idx];
                    let s_mask = b & !(1u32 << u) & !(1u32 << v);
                    links.entry(s_mask).or_default().push((u, v, w));
                }
            }
        }

        let mut max_link_hessian_lam2 = f64::NEG_INFINITY;
        for (_, pairs) in &links {
            // Collect active elements in this rank-2 link
            let mut active = Vec::new();
            let mut seen = vec![false; self.n_ground];
            for &(u, v, _) in pairs {
                if !seen[u] {
                    seen[u] = true;
                    active.push(u);
                }
                if !seen[v] {
                    seen[v] = true;
                    active.push(v);
                }
            }
            active.sort_unstable();
            let m = active.len();
            let mut pos = vec![0usize; self.n_ground];
            for (idx, &el) in active.iter().enumerate() {
                pos[el] = idx;
            }
            let mut hess = vec![0.0; m * m];
            for &(u, v, w) in pairs {
                let pu = pos[u];
                let pv = pos[v];
                hess[pu * m + pv] += w;
                hess[pv * m + pu] += w;
            }
            let eigs = jacobi_eig_desc(&hess, m);
            let l2 = if eigs.len() >= 2 { eigs[1] } else { -1.0 };
            // Normalize by l1 so scale-invariant!
            let l1 = if !eigs.is_empty() && eigs[0].abs() > 1e-15 { eigs[0] } else { 1.0 };
            let rel_l2 = l2 / l1;
            if rel_l2 > max_link_hessian_lam2 {
                max_link_hessian_lam2 = rel_l2;
            }
        }
        let lorentzian_signature_ok = max_link_hessian_lam2 <= 1e-9;

        // 3. Mason III Ultra-Log-Concavity check
        let ic = self.independent_set_counts(extra_singletons);
        let mut mason_ulc_min_ratio = f64::INFINITY;
        for k in 1..r {
            let lhs = (ic[k] as f64) * (ic[k] as f64);
            let factor = ((k + 1) as f64 / (k as f64))
                * (((n - k + 1) as f64) / ((n - k) as f64));
            let rhs = factor * (ic[k - 1] as f64) * (ic[k + 1] as f64);
            if rhs > 0.0 {
                let ratio = lhs / rhs;
                if ratio < mason_ulc_min_ratio {
                    mason_ulc_min_ratio = ratio;
                }
            }
        }

        // 4. Rayleigh Negative Correlation check: max_{i != j} Cov(X_i, X_j)
        let mut p_single = vec![0.0; self.n_ground];
        let mut p_pair = vec![0.0; self.n_ground * self.n_ground];
        for &(b, w) in &self.bases {
            let prob = w / total_w;
            for i in 0..self.n_ground {
                if (b >> i) & 1 == 1 {
                    p_single[i] += prob;
                    for j in (i + 1)..self.n_ground {
                        if (b >> j) & 1 == 1 {
                            p_pair[i * self.n_ground + j] += prob;
                        }
                    }
                }
            }
        }
        let mut max_pairwise_cov = f64::NEG_INFINITY;
        for i in 0..self.n_ground {
            for j in (i + 1)..self.n_ground {
                let cov = p_pair[i * self.n_ground + j] - p_single[i] * p_single[j];
                if cov > max_pairwise_cov {
                    max_pairwise_cov = cov;
                }
            }
        }

        // 5. Exact ALOV Basis-Exchange Down-Up Walk P_r^{down-up} = D_r U_{r-1}
        // Group bases by (r-1)-subsets (ridges)
        let mut ridge_map: BTreeMap<u32, Vec<(usize, f64)>> = BTreeMap::new();
        for (bi, &(b, w)) in self.bases.iter().enumerate() {
            for i in 0..self.n_ground {
                if (b >> i) & 1 == 1 {
                    let ridge = b & !(1u32 << i);
                    ridge_map.entry(ridge).or_default().push((bi, w));
                }
            }
        }
        let ridges: Vec<(u32, Vec<(usize, f64)>, f64)> = ridge_map
            .into_iter()
            .map(|(rm, vec)| {
                let sw: f64 = vec.iter().map(|&(_, w)| w).sum();
                (rm, vec, sw)
            })
            .collect();

        // Compute exact lambda_2 via symmetric matrix S = D^{1/2} P D^{-1/2} (if m_b <= 150)
        // or power iteration on orthogonal complement of sqrt(pi)
        let pi: Vec<f64> = self.bases.iter().map(|&(_, w)| w / total_w).collect();
        let step_alov = |p: &[f64]| -> Vec<f64> {
            let mut pn = vec![0.0; m_b];
            for (_, members, sw) in &ridges {
                let mut mass = 0.0;
                for &(bi, _) in members {
                    mass += p[bi] / (r as f64);
                }
                for &(bj, wj) in members {
                    pn[bj] += mass * (wj / *sw);
                }
            }
            pn
        };

        let alov_du_lam2 = if m_b <= 140 {
            let mut sym = vec![0.0; m_b * m_b];
            for (_, members, sw) in &ridges {
                for &(bi, wi) in members {
                    for &(bj, wj) in members {
                        // P(bi -> bj) = (1/r) * (wj / sw)
                        // S(bi, bj) = sqrt(wi / wj) * P(bi -> bj) = sqrt(wi * wj) / (r * sw)
                        sym[bi * m_b + bj] += (wi * wj).sqrt() / ((r as f64) * (*sw));
                    }
                }
            }
            let eigs = jacobi_eig_desc(&sym, m_b);
            if eigs.len() >= 2 { eigs[1] } else { 0.0 }
        } else {
            // Exact orthogonalized power iteration on S
            let sqrt_pi: Vec<f64> = pi.iter().map(|&x| x.sqrt()).collect();
            let mut v: Vec<f64> = (0..m_b).map(|i| ((i as f64) * 0.73 + 0.17).sin()).collect();
            let dot0: f64 = v.iter().zip(sqrt_pi.iter()).map(|(a, b)| a * b).sum();
            for i in 0..m_b {
                v[i] -= dot0 * sqrt_pi[i];
            }
            let mut lam = 0.0;
            for _ in 0..200 {
                let nrm: f64 = v.iter().map(|x| x * x).sum::<f64>().sqrt();
                for x in &mut v {
                    *x /= nrm;
                }
                // Apply S v = D^{-1/2} (P^T (D^{1/2} v)) -> since P is pi-reversible,
                // (S v)_i = sum_j (sqrt(pi_i) P_{ij} / sqrt(pi_j)) v_j = (1/sqrt(pi_i)) * step_alov(v * sqrt(pi))_i
                let scaled: Vec<f64> = v.iter().zip(sqrt_pi.iter()).map(|(a, b)| a * b).collect();
                let stepped = step_alov(&scaled);
                let mut wv: Vec<f64> = stepped.iter().zip(sqrt_pi.iter()).map(|(a, b)| a / b).collect();
                let dot: f64 = wv.iter().zip(sqrt_pi.iter()).map(|(a, b)| a * b).sum();
                for i in 0..m_b {
                    wv[i] -= dot * sqrt_pi[i];
                }
                lam = wv.iter().zip(v.iter()).map(|(a, b)| a * b).sum();
                v = wv;
            }
            lam
        };

        // 6. TV distance after 20 steps: ALOV Down-Up vs Naive Edge-Swap Metropolis
        // Start from the minimum-weight (or index 0) basis
        let start_b = 0usize;
        let mut p_alov = vec![0.0; m_b];
        p_alov[start_b] = 1.0;
        for _ in 0..20 {
            p_alov = step_alov(&p_alov);
        }
        let tv20_alov_du: f64 = 0.5
            * p_alov
                .iter()
                .zip(pi.iter())
                .map(|(a, b)| (a - b).abs())
                .sum::<f64>();

        // Naive Edge-Swap Metropolis: pick random i in B (prob 1/r), random j in E \ B (prob 1/(n-r));
        // if (B \ {i}) U {j} is a basis B', accept with prob min(1, w(B') / w(B)), else stay at B!
        let basis_lookup: BTreeMap<u32, usize> = self
            .bases
            .iter()
            .enumerate()
            .map(|(idx, &(m, _))| (m, idx))
            .collect();
        let mut p_met = vec![0.0; m_b];
        p_met[start_b] = 1.0;
        let denom_prop = (r * (self.n_ground - r)) as f64;
        for _ in 0..20 {
            let mut pn = vec![0.0; m_b];
            for (bi, &(b, wb)) in self.bases.iter().enumerate() {
                if p_met[bi] == 0.0 {
                    continue;
                }
                let mut stay_prob = 1.0;
                for i in 0..self.n_ground {
                    if (b >> i) & 1 == 0 {
                        continue;
                    }
                    for j in 0..self.n_ground {
                        if (b >> j) & 1 == 1 {
                            continue;
                        }
                        let cand = (b & !(1u32 << i)) | (1u32 << j);
                        if let Some(&bj) = basis_lookup.get(&cand) {
                            let wj = self.bases[bj].1;
                            let acc = (wj / wb).min(1.0);
                            let move_p = acc / denom_prop;
                            pn[bj] += p_met[bi] * move_p;
                            stay_prob -= move_p;
                        }
                    }
                }
                pn[bi] += p_met[bi] * stay_prob.max(0.0);
            }
            p_met = pn;
        }
        let tv20_naive_metropolis: f64 = 0.5
            * p_met
                .iter()
                .zip(pi.iter())
                .map(|(a, b)| (a - b).abs())
                .sum::<f64>();

        MatroidHodgeReport {
            name: name.to_string(),
            n_ground: n,
            rank: r,
            n_bases: m_b,
            exchange_axiom_ok,
            max_link_hessian_lam2,
            lorentzian_signature_ok,
            mason_ulc_min_ratio,
            max_pairwise_cov,
            alov_du_lam2,
            alov_bound: 1.0 - 1.0 / (r as f64),
            tv20_alov_du,
            tv20_naive_metropolis,
        }
    }
}

/// Uniform matroid U_{r,n} with optional element weights.
fn build_uniform_matroid(r: usize, n: usize, weights: &[f64]) -> WeightedBasisComplex {
    let mut bases = Vec::new();
    for mask in 0u32..(1u32 << n) {
        if mask.count_ones() as usize == r {
            let mut w = 1.0;
            for i in 0..n {
                if (mask >> i) & 1 == 1 {
                    w *= weights[i];
                }
            }
            bases.push((mask, w));
        }
    }
    WeightedBasisComplex { n_ground: n, rank: r, bases }
}

/// Graphic matroid M(G) of spanning trees of a connected graph with edge weights.
fn build_graphic_matroid(n_verts: usize, edges: &[(usize, usize, f64)]) -> WeightedBasisComplex {
    let m = edges.len();
    let r = n_verts - 1;
    let mut bases = Vec::new();
    for mask in 0u32..(1u32 << m) {
        if mask.count_ones() as usize != r {
            continue;
        }
        // Check acyclicity / connectivity via union-find
        let mut parent: Vec<usize> = (0..n_verts).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        let mut ok = true;
        let mut w = 1.0;
        for ei in 0..m {
            if (mask >> ei) & 1 == 1 {
                let (u, v, ew) = edges[ei];
                let ru = find(&mut parent, u);
                let rv = find(&mut parent, v);
                if ru == rv {
                    ok = false;
                    break;
                }
                parent[ru] = rv;
                w *= ew;
            }
        }
        if ok {
            bases.push((mask, w));
        }
    }
    WeightedBasisComplex { n_ground: m, rank: r, bases }
}

/// Parametric Split-Clique Rank-2 Complex C_m(eta) on 2m elements (A U B):
/// Intra-cluster pairs weight 1.0; cross-cluster pairs weight eta > 0.
/// Exact Hodge-Riemann signature transition at eta_c = (m - 1) / m!
fn build_split_clique_rank2(m: usize, eta: f64) -> WeightedBasisComplex {
    let n = 2 * m;
    let mut bases = Vec::new();
    for i in 0..n {
        for j in (i + 1)..n {
            let same = (i / m) == (j / m);
            let w = if same { 1.0 } else { eta };
            if w > 0.0 {
                bases.push(((1u32 << i) | (1u32 << j), w));
            }
        }
    }
    WeightedBasisComplex { n_ground: n, rank: 2, bases }
}

/// Non-matroidal disconnected-basis complex: U_{3,4} U U_{3,4} on 8 disjoint elements.
fn build_disjoint_cliques_nonmatroid() -> WeightedBasisComplex {
    let mut bases = Vec::new();
    for mask in 0u32..(1u32 << 4) {
        if mask.count_ones() == 3 {
            bases.push((mask, 1.0));
            bases.push((mask << 4, 1.0));
        }
    }
    WeightedBasisComplex { n_ground: 8, rank: 3, bases }
}

fn print_rep(r: &MatroidHodgeReport) {
    println!(
        "{:<24} | n={:2} r={} B={:3} | Exch={:<5} HR={:<5} (l2={:+.4}) | MasonULC={:.4} | maxCov={:+.4} | ALOV={:.4} (<={:.4}) | TV20(ALOV)={:.4} vs Met={:.4}",
        r.name, r.n_ground, r.rank, r.n_bases,
        r.exchange_axiom_ok, r.lorentzian_signature_ok, r.max_link_hessian_lam2,
        r.mason_ulc_min_ratio, r.max_pairwise_cov,
        r.alov_du_lam2, r.alov_bound,
        r.tv20_alov_du, r.tv20_naive_metropolis
    );
}

fn main() {
    println!("=== ROUND 2 STAGE 1: MATROID HODGE / MASON ULC / ALOV EXACT ORACLE ===");

    // K_4 edges
    let k4_unif: Vec<(usize, usize, f64)> = vec![
        (0, 1, 1.0), (0, 2, 1.0), (0, 3, 1.0), (1, 2, 1.0), (1, 3, 1.0), (2, 3, 1.0),
    ];
    let k4_skew: Vec<(usize, usize, f64)> = vec![
        (0, 1, 1.0), (0, 2, 2.0), (0, 3, 4.0), (1, 2, 8.0), (1, 3, 12.0), (2, 3, 16.0),
    ];
    // Wheel W_5 (5 vertices, 8 edges, rank 4, 45 spanning trees)
    let w5_skew: Vec<(usize, usize, f64)> = vec![
        (0, 1, 1.0), (0, 2, 3.0), (0, 3, 6.0), (0, 4, 12.0),
        (1, 2, 2.0), (2, 3, 5.0), (3, 4, 9.0), (4, 1, 15.0),
    ];
    // K_5 (5 vertices, 10 edges, rank 4, 125 spanning trees) with 12x skew
    let mut k5_skew = Vec::new();
    let mut ew = 1.0;
    for i in 0..5 {
        for j in (i + 1)..5 {
            k5_skew.push((i, j, ew));
            ew *= 1.32;
        }
    }

    let u26 = build_uniform_matroid(2, 6, &[1.0; 6]);
    let u36 = build_uniform_matroid(3, 6, &[1.0; 6]);
    let u38_skew = build_uniform_matroid(3, 8, &[1.0, 2.0, 3.0, 5.0, 8.0, 10.0, 12.0, 15.0]);
    let mk4 = build_graphic_matroid(4, &k4_unif);
    let mk4_sk = build_graphic_matroid(4, &k4_skew);
    let mw5_sk = build_graphic_matroid(5, &w5_skew);
    let mk5_sk = build_graphic_matroid(5, &k5_skew);
    let u34 = build_uniform_matroid(3, 4, &[1.0; 4]);
    let nonmat_disj = build_disjoint_cliques_nonmatroid();

    for (nm, cx, ex) in [
        ("Uniform U_{2,6}", &u26, 0),
        ("Uniform U_{3,6}", &u36, 0),
        ("Uniform U_{3,8} skew15", &u38_skew, 0),
        ("Graphic M(K_4) unif", &mk4, 0),
        ("Graphic M(K_4) skew16", &mk4_sk, 0),
        ("Graphic M(W_5) skew15", &mw5_sk, 0),
        ("Graphic M(K_5) skew12", &mk5_sk, 0),
        ("NonMat K_4^(2)+2iso", &u34, 2),
        ("NonMat Disj U34+U34", &nonmat_disj, 0),
    ] {
        print_rep(&cx.analyze(nm, ex));
    }

    println!("\n=== HODGE-RIEMANN SIGNATURE BOUNDARY SWEEP C_4(eta) (exact eta_c = 3/4 = 0.7500) ===");
    for &eta in &[1.00, 0.85, 0.75, 0.60, 0.40, 0.20, 0.08, 0.02] {
        let cx = build_split_clique_rank2(4, eta);
        let r = cx.analyze(&format!("SplitC4(eta={:.2})", eta), 0);
        println!(
            "eta={:.2} | HR_ok={:<5} | rel_l2={:+.6} (exact={:+.6}) | ALOV_lam2={:.6} (bound=0.5) | TV20(ALOV)={:.6} | maxCov={:+.5}",
            eta, r.lorentzian_signature_ok,
            r.max_link_hessian_lam2, (3.0 - 4.0 * eta) / (3.0 + 4.0 * eta),
            r.alov_du_lam2, r.tv20_alov_du, r.max_pairwise_cov
        );
    }
}
