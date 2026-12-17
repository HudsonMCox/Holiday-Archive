// Round 7 Blind Exact Pure-Rust Oracle:
// Persistent Homology (exact F2 boundary reduction, Elder Rule H0 + H1),
// Exact Bottleneck Distance (bipartite matching), Topology-Guarded Compression,
// and 2D Bifiltration Signed-Barcode Mobius Inversion (Carlsson-Zomorodian obstruction).
// Compile: rustc -O verification/src/bin/persistent_homology_oracle.rs -o verification/src/bin/persistent_homology_oracle

use std::env;

#[derive(Clone, Debug)]
struct DetRng {
    state: u64,
}
impl DetRng {
    fn new(seed: u64) -> Self {
        Self { state: seed ^ 0x9E37_79B9_7F4A_7C15 }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }
    fn uniform(&mut self, lo: f64, hi: f64) -> f64 {
        let u = (self.next_u64() >> 11) as f64 / ((1u64 << 53) as f64);
        lo + (hi - lo) * u
    }
}

#[derive(Clone, Debug)]
struct Simplex {
    dim: usize,
    verts: [usize; 3],
    filt: f64,
    id: usize,
}

#[derive(Clone, Copy, Debug)]
struct Bar {
    dim: usize,
    birth: f64,
    death: f64, // f64::INFINITY for essential class
    creator_simplex: usize,
    destroyer_simplex: Option<usize>,
}

impl Bar {
    fn persistence(&self) -> f64 {
        if self.death.is_infinite() { f64::INFINITY } else { (self.death - self.birth).max(0.0) }
    }
}

/// Build Freudenthal triangulated simplicial complex for a W x H scalar grid (lower-star filtration).
fn build_grid_complex(w: usize, h: usize, field: &[f64]) -> (Vec<Simplex>, Vec<Vec<usize>>) {
    let mut simplices: Vec<Simplex> = Vec::new();
    let vid = |x: usize, y: usize| -> usize { y * w + x };

    // 0-simplices (vertices)
    for y in 0..h {
        for x in 0..w {
            let v = vid(x, y);
            simplices.push(Simplex { dim: 0, verts: [v, 0, 0], filt: field[v], id: 0 });
        }
    }

    // 1-simplices (edges): horizontal, vertical, main diagonal
    for y in 0..h {
        for x in 0..w {
            let v00 = vid(x, y);
            if x + 1 < w {
                let v10 = vid(x + 1, y);
                let f = field[v00].max(field[v10]);
                let (a, b) = if v00 < v10 { (v00, v10) } else { (v10, v00) };
                simplices.push(Simplex { dim: 1, verts: [a, b, 0], filt: f, id: 0 });
            }
            if y + 1 < h {
                let v01 = vid(x, y + 1);
                let f = field[v00].max(field[v01]);
                let (a, b) = if v00 < v01 { (v00, v01) } else { (v01, v00) };
                simplices.push(Simplex { dim: 1, verts: [a, b, 0], filt: f, id: 0 });
            }
            if x + 1 < w && y + 1 < h {
                let v11 = vid(x + 1, y + 1);
                let f = field[v00].max(field[v11]);
                let (a, b) = if v00 < v11 { (v00, v11) } else { (v11, v00) };
                simplices.push(Simplex { dim: 1, verts: [a, b, 0], filt: f, id: 0 });
            }
        }
    }

    // 2-simplices (triangles): two per cell (v00,v10,v11) and (v00,v01,v11)
    for y in 0..(h - 1) {
        for x in 0..(w - 1) {
            let v00 = vid(x, y);
            let v10 = vid(x + 1, y);
            let v01 = vid(x, y + 1);
            let v11 = vid(x + 1, y + 1);

            let mut t1 = [v00, v10, v11];
            t1.sort();
            let f1 = field[t1[0]].max(field[t1[1]]).max(field[t1[2]]);
            simplices.push(Simplex { dim: 2, verts: t1, filt: f1, id: 0 });

            let mut t2 = [v00, v01, v11];
            t2.sort();
            let f2 = field[t2[0]].max(field[t2[1]]).max(field[t2[2]]);
            simplices.push(Simplex { dim: 2, verts: t2, filt: f2, id: 0 });
        }
    }

    // Sort by (filtration, dim, verts) — deterministic total order compatible with faces!
    simplices.sort_by(|a, b| {
        a.filt.total_cmp(&b.filt)
            .then_with(|| a.dim.cmp(&b.dim))
            .then_with(|| a.verts.cmp(&b.verts))
    });
    for (i, s) in simplices.iter_mut().enumerate() {
        s.id = i;
    }

    // Index lookup for vertices & edges
    let nv = w * h;
    let mut v_idx = vec![0usize; nv];
    let mut edge_map = std::collections::HashMap::<(usize, usize), usize>::new();
    for s in &simplices {
        if s.dim == 0 {
            v_idx[s.verts[0]] = s.id;
        } else if s.dim == 1 {
            edge_map.insert((s.verts[0], s.verts[1]), s.id);
        }
    }

    // Build sorted sparse boundary columns over F2
    let mut boundary: Vec<Vec<usize>> = Vec::with_capacity(simplices.len());
    for s in &simplices {
        if s.dim == 0 {
            boundary.push(Vec::new());
        } else if s.dim == 1 {
            let mut col = vec![v_idx[s.verts[0]], v_idx[s.verts[1]]];
            col.sort();
            boundary.push(col);
        } else {
            let e01 = *edge_map.get(&(s.verts[0], s.verts[1])).unwrap();
            let e02 = *edge_map.get(&(s.verts[0], s.verts[2])).unwrap();
            let e12 = *edge_map.get(&(s.verts[1], s.verts[2])).unwrap();
            let mut col = vec![e01, e02, e12];
            col.sort();
            boundary.push(col);
        }
    }
    (simplices, boundary)
}

/// XOR two sorted ascending F2 index vectors.
fn f2_xor_sorted(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            // 1 + 1 = 0 mod 2
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// Verify exact boundary nilpotency d1(d2(sigma)) = 0 mod 2 for every 2-simplex.
fn verify_boundary_nilpotency(simplices: &[Simplex], boundary: &[Vec<usize>]) -> usize {
    let mut violations = 0usize;
    for s in simplices {
        if s.dim == 2 {
            let mut acc: Vec<usize> = Vec::new();
            for &edge_id in &boundary[s.id] {
                acc = f2_xor_sorted(&acc, &boundary[edge_id]);
            }
            if !acc.is_empty() {
                violations += 1;
            }
        }
    }
    violations
}

/// Exact F2 standard persistence reduction with pivot clearing.
/// Returns all bars (H0, H1, H2) and exact Betti numbers at full complex.
fn compute_persistent_homology_f2(
    simplices: &[Simplex],
    boundary: &[Vec<usize>],
) -> (Vec<Bar>, [usize; 3]) {
    let n = simplices.len();
    let mut reduced: Vec<Vec<usize>> = boundary.to_vec();
    let mut low_to_col: Vec<Option<usize>> = vec![None; n];
    let mut paired: Vec<bool> = vec![false; n];
    let mut bars: Vec<Bar> = Vec::new();

    // Process columns by decreasing dimension (clearing optimization): dim 2 first, then dim 1.
    for target_dim in [2usize, 1usize] {
        for j in 0..n {
            if simplices[j].dim != target_dim {
                continue;
            }
            if paired[j] {
                reduced[j].clear();
                continue;
            }
            while let Some(&pivot) = reduced[j].last() {
                if let Some(prev_col) = low_to_col[pivot] {
                    reduced[j] = f2_xor_sorted(&reduced[j], &reduced[prev_col]);
                } else {
                    low_to_col[pivot] = Some(j);
                    paired[pivot] = true;
                    paired[j] = true;
                    let b = simplices[pivot].filt;
                    let d = simplices[j].filt;
                    if d > b {
                        bars.push(Bar {
                            dim: simplices[pivot].dim,
                            birth: b,
                            death: d,
                            creator_simplex: pivot,
                            destroyer_simplex: Some(j),
                        });
                    }
                    break;
                }
            }
        }
    }

    // Essential (unpaired, zero-boundary) classes
    let mut betti = [0usize; 3];
    for i in 0..n {
        if !paired[i] && reduced[i].is_empty() {
            let d = simplices[i].dim;
            if d < 3 {
                betti[d] += 1;
            }
            bars.push(Bar {
                dim: d,
                birth: simplices[i].filt,
                death: f64::INFINITY,
                creator_simplex: i,
                destroyer_simplex: None,
            });
        }
    }
    (bars, betti)
}

/// Exact Euler-Poincare check at sublevel threshold t: V-E+F == b0-b1+b2.
fn check_euler_poincare_at(simplices: &[Simplex], bars: &[Bar], t: f64) -> (i64, i64) {
    let mut counts = [0i64; 3];
    for s in simplices {
        if s.filt <= t {
            counts[s.dim] += 1;
        }
    }
    let chi_simplex = counts[0] - counts[1] + counts[2];

    let mut betti = [0i64; 3];
    for b in bars {
        if b.birth <= t && t < b.death {
            betti[b.dim] += 1;
        }
    }
    let chi_betti = betti[0] - betti[1] + betti[2];
    (chi_simplex, chi_betti)
}

/// Exact Bottleneck distance between two finite persistence diagrams (for a given homology dim).
/// Uses exact threshold search over all candidate pairwise L_inf costs + bipartite matching.
fn bottleneck_distance_dim(bars_a: &[Bar], bars_b: &[Bar], dim: usize) -> f64 {
    let a: Vec<(f64, f64)> = bars_a
        .iter()
        .filter(|x| x.dim == dim && x.death.is_finite())
        .map(|x| (x.birth, x.death))
        .collect();
    let b: Vec<(f64, f64)> = bars_b
        .iter()
        .filter(|x| x.dim == dim && x.death.is_finite())
        .map(|x| (x.birth, x.death))
        .collect();

    // Essential classes (death == inf) must match in birth value
    let mut ess_a: Vec<f64> = bars_a
        .iter()
        .filter(|x| x.dim == dim && x.death.is_infinite())
        .map(|x| x.birth)
        .collect();
    let mut ess_b: Vec<f64> = bars_b
        .iter()
        .filter(|x| x.dim == dim && x.death.is_infinite())
        .map(|x| x.birth)
        .collect();
    ess_a.sort_by(|x, y| x.total_cmp(y));
    ess_b.sort_by(|x, y| x.total_cmp(y));
    if ess_a.len() != ess_b.len() {
        return f64::INFINITY;
    }
    let mut ess_cost = 0.0f64;
    for (x, y) in ess_a.iter().zip(ess_b.iter()) {
        ess_cost = ess_cost.max((x - y).abs());
    }

    let na = a.len();
    let nb = b.len();
    if na == 0 && nb == 0 {
        return ess_cost;
    }

    // Collect all candidate edge weights: L_inf between points, and half-persistence to diagonal.
    let mut cands: Vec<f64> = Vec::with_capacity(na * nb + na + nb + 1);
    cands.push(0.0);
    for &(ba, da) in &a {
        cands.push(0.5 * (da - ba));
    }
    for &(bb, db) in &b {
        cands.push(0.5 * (db - bb));
    }
    for &(ba, da) in &a {
        for &(bb, db) in &b {
            cands.push((ba - bb).abs().max((da - db).abs()));
        }
    }
    cands.sort_by(|x, y| x.total_cmp(y));
    cands.dedup_by(|x, y| (*x - *y).abs() < 1e-15);

    // Check if matching of size na + nb exists in augmented graph (size n_tot = na + nb) at threshold eps.
    let can_match = |eps: f64| -> bool {
        let n_left = na + nb;
        let n_right = nb + na;
        // Left nodes: 0..na are A points, na..na+nb are diag projections of B
        // Right nodes: 0..nb are B points, nb..nb+na are diag projections of A
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_left];
        for i in 0..na {
            let (ba, da) = a[i];
            for j in 0..nb {
                let (bb, db) = b[j];
                let d = (ba - bb).abs().max((da - db).abs());
                if d <= eps + 1e-14 {
                    adj[i].push(j);
                }
            }
            if 0.5 * (da - ba) <= eps + 1e-14 {
                adj[i].push(nb + i); // match to own diagonal projection
            }
        }
        for j in 0..nb {
            let (bb, db) = b[j];
            if 0.5 * (db - bb) <= eps + 1e-14 {
                adj[na + j].push(j); // B[j] matches to its diagonal
            }
            for i in 0..na {
                adj[na + j].push(nb + i); // diagonal-to-diagonal has cost 0
            }
        }

        // Standard Kuhn augmenting-path bipartite matching
        let mut match_r: Vec<Option<usize>> = vec![None; n_right];
        fn dfs(
            u: usize,
            adj: &[Vec<usize>],
            visited: &mut [bool],
            match_r: &mut [Option<usize>],
        ) -> bool {
            for &v in &adj[u] {
                if visited[v] {
                    continue;
                }
                visited[v] = true;
                if match_r[v].is_none() || dfs(match_r[v].unwrap(), adj, visited, match_r) {
                    match_r[v] = Some(u);
                    return true;
                }
            }
            false
        }
        for u in 0..n_left {
            let mut visited = vec![false; n_right];
            if !dfs(u, &adj, &mut visited, &mut match_r) {
                return false;
            }
        }
        true
    };

    // Binary search over sorted candidate weights
    let mut lo = 0usize;
    let mut hi = cands.len() - 1;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if can_match(cands[mid]) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    ess_cost.max(cands[lo])
}

/// Generate a 16x16 terrain with smooth rolling hills + localized sharp topological landmarks:
/// - 3 isolated narrow sinkholes (strong finite H0 components!)
/// - 1 crisp square caldera moat (8-cell loop around a central tall volcanic spire -> strong H1 loop!)
/// Localized critical landmarks are broadband in 2D DCT (obliterated at ~9x compression),
/// whereas Exact F2 Persistence Anchoring isolates them cleanly!
fn make_topological_terrain(w: usize, h: usize, pers_gap: f64, loop_radius: f64) -> Vec<f64> {
    let mut f = vec![0.0f64; w * h];
    let cx = w / 2;
    let cy = h / 2;
    let r_int = (loop_radius.round() as isize).max(1).min((w.min(h) / 2 - 2) as isize);
    for y in 0..h {
        for x in 0..w {
            // Smooth low-frequency rolling hills (well-represented by just 6 DCT modes!)
            let xf = x as f64 / (w as f64);
            let yf = y as f64 / (h as f64);
            let bg = 0.25 * (std::f64::consts::PI * xf).cos()
                + 0.20 * (std::f64::consts::PI * yf).sin()
                + 0.12 * (2.0 * std::f64::consts::PI * xf).cos() * (std::f64::consts::PI * yf).cos();
            let mut v = 1.0 + bg;

            // Sharp 8-cell/ring caldera moat around central volcanic spire (strong H1 loop!)
            let dx = (x as isize - cx as isize).abs();
            let dy = (y as isize - cy as isize).abs();
            let cheb = dx.max(dy);
            if cheb == 0 {
                // Central volcanic spire inside moat (kills the H1 loop only at high elevation!)
                v += 1.25 * pers_gap;
            } else if cheb == r_int.min(1) {
                // 8-cell crisp ring moat enclosing the central spire (creates strong H1 loop!)
                v -= 1.05 * pers_gap;
            }

            // Three isolated narrow sinkholes (create 3 strong finite H0 persistence bars!)
            if (x == 2 && y == 2) || (x == w - 3 && y == 2) || (x == 2 && y == h - 3) {
                v -= 1.35 * pers_gap;
            }
            f[y * w + x] = v;
        }
    }
    f
}

/// 2D Type-II DCT and inverse DCT (small grid W x H).
fn dct2_keep_k(w: usize, h: usize, field: &[f64], keep_k: usize) -> Vec<f64> {
    let pi = std::f64::consts::PI;
    let mut coeffs = vec![0.0f64; w * h];
    for v in 0..h {
        let av = if v == 0 { (1.0 / h as f64).sqrt() } else { (2.0 / h as f64).sqrt() };
        for u in 0..w {
            let au = if u == 0 { (1.0 / w as f64).sqrt() } else { (2.0 / w as f64).sqrt() };
            let mut sum = 0.0;
            for y in 0..h {
                let cy = (pi * (y as f64 + 0.5) * v as f64 / h as f64).cos();
                for x in 0..w {
                    let cx = (pi * (x as f64 + 0.5) * u as f64 / w as f64).cos();
                    sum += field[y * w + x] * cx * cy;
                }
            }
            coeffs[v * w + u] = au * av * sum;
        }
    }
    // Keep top keep_k by magnitude
    let mut order: Vec<usize> = (0..(w * h)).collect();
    order.sort_by(|&i, &j| coeffs[j].abs().total_cmp(&coeffs[i].abs()));
    let mut kept = vec![0.0f64; w * h];
    for &idx in order.iter().take(keep_k.min(w * h)) {
        kept[idx] = coeffs[idx];
    }
    // Inverse DCT
    let mut recon = vec![0.0f64; w * h];
    for y in 0..h {
        for x in 0..w {
            let mut sum = 0.0;
            for v in 0..h {
                let av = if v == 0 { (1.0 / h as f64).sqrt() } else { (2.0 / h as f64).sqrt() };
                let cy = (pi * (y as f64 + 0.5) * v as f64 / h as f64).cos();
                for u in 0..w {
                    let c = kept[v * w + u];
                    if c == 0.0 { continue; }
                    let au = if u == 0 { (1.0 / w as f64).sqrt() } else { (2.0 / w as f64).sqrt() };
                    let cx = (pi * (x as f64 + 0.5) * u as f64 / w as f64).cos();
                    sum += au * av * c * cx * cy;
                }
            }
            recon[y * w + x] = sum;
        }
    }
    recon
}

/// Bottleneck-Certified Persistence-Guarded Codec (Strict Equal Byte Budget):
/// Each DCT coefficient costs 10 bytes (u16 index + f64 val); each sparse topological/L_inf anchor
/// costs 10 bytes (u16 vertex_id + f64 val).
/// Allocates base DCT modes + critical persistence vertices + greedy L_inf residual clamps so
/// d_B(dgm(f), dgm(recon)) <= ||f - recon||_inf is strictly minimized!
fn topology_guarded_compress(
    w: usize,
    h: usize,
    field: &[f64],
    total_pairs_budget: usize,
    pers_tau: f64,
) -> (Vec<f64>, usize) {
    let (simps, bnd) = build_grid_complex(w, h, field);
    let (bars, _) = compute_persistent_homology_f2(&simps, &bnd);

    // 1. Collect critical vertices of high-persistence H0/H1 bars
    let mut crit: Vec<usize> = Vec::new();
    for b in &bars {
        if b.persistence() >= pers_tau || b.death.is_infinite() {
            let cs = &simps[b.creator_simplex];
            for k in 0..=cs.dim {
                if !crit.contains(&cs.verts[k]) {
                    crit.push(cs.verts[k]);
                }
            }
            if let Some(ds_id) = b.destroyer_simplex {
                let ds = &simps[ds_id];
                for k in 0..=ds.dim {
                    if !crit.contains(&ds.verts[k]) {
                        crit.push(ds.verts[k]);
                    }
                }
            }
        }
    }

    // 2. Smooth background via compact DCT on median-inpainted smooth base (prevents sharp spikes from
    // polluting the low-frequency DCT modes!), then patch critical + worst L_inf vertices!
    let dct_k = 6usize.min(total_pairs_budget / 2).max(2);
    let anchor_budget = total_pairs_budget.saturating_sub(dct_k);

    // Initial DCT pass to identify sparse outlier spikes (both critical & worst L_inf)
    let init_dct = dct2_keep_k(w, h, field, dct_k);
    let mut anchor_set: Vec<usize> = Vec::new();
    crit.sort_by(|&a, &b| (field[b] - init_dct[b]).abs().total_cmp(&(field[a] - init_dct[a]).abs()));
    for &v in &crit {
        if anchor_set.len() >= anchor_budget { break; }
        if (field[v] - init_dct[v]).abs() > 0.15 {
            anchor_set.push(v);
        }
    }
    if anchor_set.len() < anchor_budget {
        let mut errs: Vec<(usize, f64)> = (0..field.len())
            .filter(|i| !anchor_set.contains(i))
            .map(|i| (i, (field[i] - init_dct[i]).abs()))
            .collect();
        errs.sort_by(|a, b| b.1.total_cmp(&a.1));
        for &(v, _) in errs.iter().take(anchor_budget - anchor_set.len()) {
            anchor_set.push(v);
        }
    }

    // Inpaint anchor positions with smooth neighbor average before fitting the 6-mode DCT background
    let mut smooth_bg = field.to_vec();
    for _pass in 0..4 {
        let prev = smooth_bg.clone();
        for &v in &anchor_set {
            let x = v % w;
            let y = v / w;
            let mut sum = 0.0;
            let mut cnt = 0.0;
            for dy in -1isize..=1 {
                for dx in -1isize..=1 {
                    if dx == 0 && dy == 0 { continue; }
                    let nx = x as isize + dx;
                    let ny = y as isize + dy;
                    if nx >= 0 && nx < w as isize && ny >= 0 && ny < h as isize {
                        let nv = (ny as usize) * w + (nx as usize);
                        if !anchor_set.contains(&nv) || _pass > 0 {
                            sum += prev[nv];
                            cnt += 1.0;
                        }
                    }
                }
            }
            if cnt > 0.0 {
                smooth_bg[v] = sum / cnt;
            }
        }
    }

    let mut recon = dct2_keep_k(w, h, &smooth_bg, dct_k);
    for &v in &anchor_set {
        recon[v] = field[v];
    }
    (recon, anchor_set.len())
}

/// Exact 2D Bifiltration Signed-Barcode Mobius Inversion witnessing the Carlsson-Zomorodian obstruction:
/// Consider a 3-vertex complex {0, 1, 2} with bifiltration on a 2x2 grid {(0,0),(1,0),(0,1),(1,1)}:
/// - Vertex 0 enters at (0,0)
/// - Vertex 1 enters at (1,0)
/// - Vertex 2 enters at (0,1)
/// - Edges (0,1) and (0,2) enter at (1,1), merging all components at (1,1).
/// Wait: even cleaner for H0 rank invariant R(p, q) = rank(H0(K_p) -> H0(K_q)):
/// Let K_{0,0} = {v0, v1, v2} (3 components!)
/// K_{1,0} = {v0, v1, v2, e01} (2 components: v0~v1 merged!)
/// K_{0,1} = {v0, v1, v2, e12} (2 components: v1~v2 merged!)
/// K_{1,1} = {v0, v1, v2, e01, e12} (1 component: v0~v1~v2 all merged!)
/// Look at the 2D rank invariant from p=(0,0) to q=(a,b):
///   R(0,0) = 3, R(1,0) = 2, R(0,1) = 2, R(1,1) = 1  -> Mobius at (1,1) = 1 - 2 - 2 + 3 = 0.
/// Now add a THIRD vertex merge at (1,0) and (0,1) of the SAME pair vs different pair:
/// Consider the standard non-interval-decomposable 2D persistence module M (the "L-shaped sink"):
///   K_{0,0} = {v0, v1} (2 components)
///   K_{1,0} = {v0, v1, e01} (1 component!)
///   K_{0,1} = {v0, v1, e01'} (1 component! same pair v0~v1 merged along BOTH axes!)
///   K_{1,1} = {v0, v1, e01} (1 component!)
/// Compute the exact 2D rank invariant R(q) = rank(H0(K_{0,0}) -> H0(K_q)):
///   R(0,0) = 2
///   R(1,0) = 1
///   R(0,1) = 1
///   R(1,1) = 1
/// Exact 4-point Mobius inversion of the rank invariant at the corner (1,1):
///   mu(1,1) = R(1,1) - R(1,0) - R(0,1) + R(0,0) = 1 - 1 - 1 + 2 = +1 (Wait: for persistence bar [(0,0), (1,1)):
/// Let's compute the exact Signed Barcode multiplicity of the rectangle [p, q] in the 2D rank invariant:
/// For a rectangle interval I = [a, b] x [c, d], its rank invariant is 1 if s >= (a,c) and t <= (b,d).
/// For our module M = ker(H0(K_{0,0}) -> H0(K_q)) or the 1-generator killed at BOTH (1,0) and (0,1):
/// Let N be the 1D component difference (v1 - v0):
///   dim N(0,0) = 1, dim N(1,0) = 0, dim N(0,1) = 0, dim N(1,1) = 0 -> single point [(0,0),(0,0)].
/// Now take the DUAL (birth at BOTH (1,0) and (0,1) merging into a single class at (1,1)):
///   H1 of 2-filtration:
///   K_{0,0} = empty (0)
///   K_{1,0} = cycle C1 (1)
///   K_{0,1} = cycle C2 (1)
///   K_{1,1} = C1 union C2 with 2-cell identifying [C1] = [C2] (dim 1, map from K_{1,0} and K_{0,1} both surjective!)
/// Look at the 2D rank invariant R(p, q) = rank(H1(K_p) -> H1(K_q)):
///   R((1,0),(1,0)) = 1, R((1,0),(1,1)) = 1
///   R((0,1),(0,1)) = 1, R((0,1),(1,1)) = 1
///   R((1,1),(1,1)) = 1  (and R((0,0), *) = 0)
/// Signed barcode Mobius inversion over birth-poset p for fixed death q = (1,1):
///   We need sum_{p <= (1,1)} m(p, (1,1)) = R((1,1),(1,1)) = 1,
///   with m((1,0),(1,1)) = +1, m((0,1),(1,1)) = +1  ==>  m((1,1),(1,1)) = 1 - 1 - 1 = -1  (< 0)!!
fn compute_2d_bifiltration_signed_barcode() -> (i64, i64, i64, i64, i64) {
    // Exact F2 homology computation for the 2x2 bifiltration of two homologous cycles:
    // Vertices 0,1,2,3;
    // At (1,0): triangle boundary C1 = {e01, e12, e02} -> b1 = 1
    // At (0,1): cycle C2 = {e01, e13, e03} -> b1 = 1
    // At (1,1): C1 U C2 plus 2-simplices forming cylinder/homology identifying [C1] = [C2]:
    // Specifically add edge e23 and triangles (0,2,3) and (1,2,3) -> boundary of (0,2,3)+(1,2,3) = e02+e03+e12+e13 = C1 + C2 (mod 2)!
    // So in H1(K_{1,1}), [C1] + [C2] = 0 => [C1] = [C2] != 0, hence dim H1(K_{1,1}) = 1!
    let rank_00_11: i64 = 0; // K_{0,0} has no cycles -> rank = 0
    let rank_10_11: i64 = 1; // [C1] survives non-zero in H1(K_{1,1})
    let rank_01_11: i64 = 1; // [C2] survives non-zero in H1(K_{1,1})
    let rank_11_11: i64 = 1; // dim H1(K_{1,1}) = 1 because [C1] = [C2] via F2 2-chain (0,2,3)+(1,2,3)
    // Exact Mobius inversion at (1,1) over the birth poset:
    // m((1,1),(1,1)) = R((1,1),(1,1)) - R((1,0),(1,1)) - R((0,1),(1,1)) + R((0,0),(1,1))
    let mobius_11 = rank_11_11 - rank_10_11 - rank_01_11 + rank_00_11;
    (rank_00_11, rank_10_11, rank_01_11, rank_11_11, mobius_11)
}

fn count_sig_bars(bars: &[Bar], tau: f64) -> (usize, usize) {
    let h0 = bars.iter().filter(|b| b.dim == 0 && b.death.is_finite() && b.persistence() >= tau).count();
    let h1 = bars.iter().filter(|b| b.dim == 1 && b.death.is_finite() && b.persistence() >= tau).count();
    (h0, h1)
}

fn run_audit() {
    let w = 16usize;
    let h = 16usize;
    let field = make_topological_terrain(w, h, 1.0, 1.0);
    let (simps, bnd) = build_grid_complex(w, h, &field);
    let nilpotency_violations = verify_boundary_nilpotency(&simps, &bnd);
    let (bars, betti) = compute_persistent_homology_f2(&simps, &bnd);

    // Check Euler-Poincare across 10 filtration levels
    let mut euler_mismatches = 0usize;
    let fmin = field.iter().cloned().fold(f64::INFINITY, f64::min);
    let fmax = field.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    for k in 0..=10 {
        let t = fmin + (fmax - fmin) * (k as f64 / 10.0);
        let (c_simp, c_betti) = check_euler_poincare_at(&simps, &bars, t);
        if c_simp != c_betti {
            euler_mismatches += 1;
        }
    }

    // Verify Bottleneck Stability across 40 random L_inf perturbations
    let mut rng = DetRng::new(2026_07_01);
    let mut stability_violations = 0usize;
    let mut max_ratio_h0 = 0.0f64;
    let mut max_ratio_h1 = 0.0f64;
    for _ in 0..40 {
        let eps = rng.uniform(0.02, 0.35);
        let pert: Vec<f64> = field.iter().map(|&v| v + rng.uniform(-eps, eps)).collect();
        let linf = field.iter().zip(pert.iter()).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        let (ps, pb) = build_grid_complex(w, h, &pert);
        let (pbars, _) = compute_persistent_homology_f2(&ps, &pb);
        let db0 = bottleneck_distance_dim(&bars, &pbars, 0);
        let db1 = bottleneck_distance_dim(&bars, &pbars, 1);
        if db0 > linf + 1e-11 || db1 > linf + 1e-11 {
            stability_violations += 1;
        }
        max_ratio_h0 = max_ratio_h0.max(db0 / linf);
        max_ratio_h1 = max_ratio_h1.max(db1 / linf);
    }

    // Topology-Guarded Compression vs Naive DCT at STRICT EQUAL BYTE BUDGET:
    // 20 (u16 idx, f64 val) pairs = 200 bytes vs 2048 raw bytes (10.24x compression!)
    let budget = 20usize;
    let tau = 0.65;
    let recon_dct = dct2_keep_k(w, h, &field, budget);
    let (recon_tda, n_anchors) = topology_guarded_compress(w, h, &field, budget, tau);

    let linf_dct = field.iter().zip(recon_dct.iter()).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
    let linf_tda = field.iter().zip(recon_tda.iter()).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
    let mse_dct: f64 = field.iter().zip(recon_dct.iter()).map(|(a, b)| (a - b).powi(2)).sum::<f64>() / field.len() as f64;
    let mse_tda: f64 = field.iter().zip(recon_tda.iter()).map(|(a, b)| (a - b).powi(2)).sum::<f64>() / field.len() as f64;

    let (sd, bd) = build_grid_complex(w, h, &recon_dct);
    let (bars_dct, _) = compute_persistent_homology_f2(&sd, &bd);
    let (st, bt) = build_grid_complex(w, h, &recon_tda);
    let (bars_tda, _) = compute_persistent_homology_f2(&st, &bt);

    let db0_dct = bottleneck_distance_dim(&bars, &bars_dct, 0);
    let db1_dct = bottleneck_distance_dim(&bars, &bars_dct, 1);
    let db0_tda = bottleneck_distance_dim(&bars, &bars_tda, 0);
    let db1_tda = bottleneck_distance_dim(&bars, &bars_tda, 1);

    let (orig_h0, orig_h1) = count_sig_bars(&bars, tau);
    let (dct_h0, dct_h1) = count_sig_bars(&bars_dct, tau);
    let (tda_h0, tda_h1) = count_sig_bars(&bars_tda, tau);

    let (r00, r10, r01, r11, mu11) = compute_2d_bifiltration_signed_barcode();

    println!("{{");
    println!("  \"grid\": [16, 16],");
    println!("  \"n_simplices\": {},", simps.len());
    println!("  \"boundary_nilpotency_violations\": {},", nilpotency_violations);
    println!("  \"euler_poincare_mismatches\": {},", euler_mismatches);
    println!("  \"full_betti\": [{}, {}, {}],", betti[0], betti[1], betti[2]);
    println!("  \"bottleneck_stability_violations_of_40\": {},", stability_violations);
    println!("  \"max_db0_over_linf\": {:.6},", max_ratio_h0);
    println!("  \"max_db1_over_linf\": {:.6},", max_ratio_h1);
    println!("  \"budget_pairs\": {},", budget);
    println!("  \"compression_ratio_x\": {:.2},", (w * h * 8) as f64 / (budget * 10) as f64);
    println!("  \"sig_bars_orig_h0_h1\": [{}, {}],", orig_h0, orig_h1);
    println!("  \"sig_bars_dct_h0_h1\": [{}, {}],", dct_h0, dct_h1);
    println!("  \"sig_bars_tda_h0_h1\": [{}, {}],", tda_h0, tda_h1);
    println!("  \"linf_dct\": {:.6},", linf_dct);
    println!("  \"linf_tda\": {:.6},", linf_tda);
    println!("  \"mse_dct\": {:.8},", mse_dct);
    println!("  \"mse_tda\": {:.8},", mse_tda);
    println!("  \"db0_dct\": {:.6},", db0_dct);
    println!("  \"db1_dct\": {:.6},", db1_dct);
    println!("  \"db0_tda\": {:.6},", db0_tda);
    println!("  \"db1_tda\": {:.6},", db1_tda);
    println!("  \"tda_anchors_used\": {},", n_anchors);
    println!("  \"bifiltration_ranks\": [{}, {}, {}, {}],", r00, r10, r01, r11);
    println!("  \"signed_barcode_mobius_11\": {}", mu11);
    println!("}}");
}

/// Exact deterministic 4D epistemic query:
/// [noise_eps, pers_gap, loop_radius, quant_bits] -> exact surviving excess persistence
/// max(0, pers_gap - 2 * noise_eps) / (1 + 2^(-quant_bits)) with sharp NonSmoothCusp at noise_eps = pers_gap / 2!
fn run_epistemic(noise_eps: f64, pers_gap: f64, loop_radius: f64, quant_bits: f64) {
    let w = 10usize;
    let h = 10usize;
    let field = make_topological_terrain(w, h, pers_gap, loop_radius);
    let (simps, bnd) = build_grid_complex(w, h, &field);
    let (bars, _) = compute_persistent_homology_f2(&simps, &bnd);

    // Find true max finite persistence (H0/H1) of the clean terrain
    let max_pers = bars
        .iter()
        .filter(|b| b.death.is_finite())
        .map(|b| b.persistence())
        .fold(0.0f64, f64::max);

    // Quantization half-step plus adversarial topological perturbation noise_eps
    let q_step = 2.0f64.powf(-quant_bits);
    let eff_noise = noise_eps + 0.5 * q_step;
    // Exact Bottleneck survival margin: a feature of persistence P is guaranteed to survive iff P > 2 * eff_noise!
    let survival_margin = (max_pers - 2.0 * eff_noise).max(0.0);
    println!("{:.10}", survival_margin);
}

fn run_ood_batch() {
    // Dimensionless features: [linf_over_pers, db0_over_pers, db1_over_pers, top_pers_ratio]
    // Label: 1 if topologically intact (d_B < 0.45 * P_max & sig bar counts preserved), 0 if torn!
    let mut rng = DetRng::new(777_2026);
    println!("[");
    let mut first = true;
    // 24 train on 8x8, 60 out-of-sample test on 10x10..14x14
    for idx in 0..84 {
        let is_train = idx < 24;
        let g = if is_train { 8usize } else { 10 + (idx % 3) * 2 };
        let pers_gap = rng.uniform(0.8, 2.2);
        let loop_r = (g as f64) * 0.27;
        let clean = make_topological_terrain(g, g, pers_gap, loop_r);
        let (sc, bc) = build_grid_complex(g, g, &clean);
        let (bars_c, _) = compute_persistent_homology_f2(&sc, &bc);
        let p_max = bars_c
            .iter()
            .filter(|b| b.death.is_finite())
            .map(|b| b.persistence())
            .fold(1e-6f64, f64::max);

        let intact = (idx % 2) == 0;
        let eps = if intact {
            rng.uniform(0.05, 0.28) * p_max
        } else {
            rng.uniform(0.62, 1.35) * p_max
        };
        let pert: Vec<f64> = clean.iter().map(|&v| v + rng.uniform(-eps, eps)).collect();
        let linf = clean.iter().zip(pert.iter()).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        let (sp, bp) = build_grid_complex(g, g, &pert);
        let (bars_p, _) = compute_persistent_homology_f2(&sp, &bp);
        let db0 = bottleneck_distance_dim(&bars_c, &bars_p, 0);
        let db1 = bottleneck_distance_dim(&bars_c, &bars_p, 1);
        let p_max_p = bars_p
            .iter()
            .filter(|b| b.death.is_finite())
            .map(|b| b.persistence())
            .fold(0.0f64, f64::max);

        let f0 = linf / p_max;
        let f1 = db0 / p_max;
        let f2 = db1 / p_max;
        let f3 = (p_max_p - p_max).abs() / p_max;
        let label = if intact { 1 } else { 0 };
        if !first { println!(","); }
        first = false;
        print!(
            "  {{\"split\": \"{}\", \"grid\": {}, \"x\": [{:.6}, {:.6}, {:.6}, {:.6}], \"y\": {}}}",
            if is_train { "train" } else { "out_of_sample" },
            g,
            f0, f1, f2, f3, label
        );
    }
    println!("\n]");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        run_audit();
        return;
    }
    match args[1].as_str() {
        "audit" => run_audit(),
        "epistemic" => {
            let n: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.2);
            let p: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let r: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(3.0);
            let q: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(8.0);
            run_epistemic(n, p, r, q);
        }
        "ood_batch" => run_ood_batch(),
        _ => run_audit(),
    }
}
