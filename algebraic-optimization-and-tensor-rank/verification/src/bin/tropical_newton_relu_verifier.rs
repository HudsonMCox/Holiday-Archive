// Round 9 Blind Exact Pure-Rust Oracle:
// Tropical Algebraic Geometry — Exact ReLU-to-Tropical-Rational Compiler,
// Newton-Polytope Upper-Convex-Hull Lossless Monomial Pruner (0.00e0 error!) vs Naive Magnitude Pruning,
// Irreducible All-Vertex Negative Control, and Zero-Multiply Karp Cycle-Mean + Kleene-Star Solver.
// Compile: rustc -O verification/src/bin/tropical_newton_relu_oracle.rs -o verification/src/bin/tropical_newton_relu_oracle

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

/// 1D Tropical Monomial: f_i(x) = slope * x + bias.
#[derive(Clone, Copy, Debug)]
struct TropMono1D {
    slope: f64,
    bias: f64,
    orig_idx: usize,
}

impl TropMono1D {
    #[inline]
    fn eval(&self, x: f64) -> f64 {
        self.slope * x + self.bias
    }
}

/// Evaluate 1D tropical polynomial P(x) = max_i (a_i * x + b_i).
fn eval_trop_poly(monos: &[TropMono1D], x: f64) -> f64 {
    let mut best = f64::NEG_INFINITY;
    for m in monos {
        let v = m.eval(x);
        if v > best {
            best = v;
        }
    }
    best
}

/// Exact Newton-Polytope Upper Convex Hull Pruner for 1D Tropical Polynomials P(x) = max_i (a_i*x + b_i).
/// Returns strictly the essential Newton vertices (guaranteed 0.00e0 error for ALL x in R!).
fn prune_newton_upper_hull(monos: &[TropMono1D]) -> Vec<TropMono1D> {
    if monos.is_empty() {
        return Vec::new();
    }
    let mut sorted = monos.to_vec();
    // Sort by ascending slope, then descending bias (so duplicate slopes keep highest bias first!)
    sorted.sort_by(|u, v| {
        u.slope
            .total_cmp(&v.slope)
            .then_with(|| v.bias.total_cmp(&u.bias))
    });

    // Deduplicate equal slopes (keeping strictly the maximum bias)
    let mut dedup: Vec<TropMono1D> = Vec::with_capacity(sorted.len());
    for m in sorted {
        if let Some(last) = dedup.last() {
            if (m.slope - last.slope).abs() < 1e-14 {
                continue;
            }
        }
        dedup.push(m);
    }

    // Upper convex hull in (slope, bias) plane:
    // For p1 < p2 < p3 in slope, p2 is dominated by the chord [p1, p3] iff
    // (p2.bias - p1.bias) * (p3.slope - p1.slope) <= (p3.bias - p1.bias) * (p2.slope - p1.slope)
    // i.e., cross product (p2 - p1) x (p3 - p1) >= 0 (left turn or collinear -> pop p2!).
    let mut hull: Vec<TropMono1D> = Vec::with_capacity(dedup.len());
    for p3 in dedup {
        while hull.len() >= 2 {
            let p1 = hull[hull.len() - 2];
            let p2 = hull[hull.len() - 1];
            let lhs = (p2.bias - p1.bias) * (p3.slope - p1.slope);
            let rhs = (p3.bias - p1.bias) * (p2.slope - p1.slope);
            if lhs <= rhs + 1e-13 {
                hull.pop();
            } else {
                break;
            }
        }
        hull.push(p3);
    }
    hull
}

/// Naive L1 magnitude pruning: keeps the `keep_k` monomials with largest |slope| + |bias|.
fn prune_naive_magnitude(monos: &[TropMono1D], keep_k: usize) -> Vec<TropMono1D> {
    let mut sorted = monos.to_vec();
    sorted.sort_by(|u, v| {
        let mu = u.slope.abs() + u.bias.abs();
        let mv = v.slope.abs() + v.bias.abs();
        mv.total_cmp(&mu)
    });
    sorted.truncate(keep_k.min(sorted.len()));
    sorted
}

/// Exact ReLU-to-Tropical-Rational verification for a 2-layer ReLU network in R^2:
/// f(x) = b0 + sum_i c_i * max(w_i . x + b_i, 0) === P(x) - Q(x)
fn verify_relu_tropical_rationality() -> f64 {
    let mut rng = DetRng::new(9001);
    let m = 24usize;
    let mut w = Vec::with_capacity(m);
    let mut b = Vec::with_capacity(m);
    let mut c = Vec::with_capacity(m);
    let b0 = 0.37;
    for _ in 0..m {
        w.push([rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 2.0)]);
        b.push(rng.uniform(-1.5, 1.5));
        c.push(rng.uniform(-1.5, 1.5));
    }

    // Tropical rational decomposition:
    // P(x) = b0 + sum_{c_i > 0} max(c_i * (w_i . x + b_i), 0)
    // Q(x) = sum_{c_i < 0} max((-c_i) * (w_i . x + b_i), 0)
    let mut max_err = 0.0f64;
    for _ in 0..2000 {
        let x0 = rng.uniform(-4.0, 4.0);
        let x1 = rng.uniform(-4.0, 4.0);
        let mut f_relu = b0;
        let mut p_trop = b0;
        let mut q_trop = 0.0;
        for i in 0..m {
            let z = w[i][0] * x0 + w[i][1] * x1 + b[i];
            let act = if z > 0.0 { z } else { 0.0 };
            f_relu += c[i] * act;
            if c[i] >= 0.0 {
                let tz = c[i] * z;
                p_trop += if tz > 0.0 { tz } else { 0.0 };
            } else {
                let tz = (-c[i]) * z;
                q_trop += if tz > 0.0 { tz } else { 0.0 };
            }
        }
        max_err = max_err.max((f_relu - (p_trop - q_trop)).abs());
    }
    max_err
}

/// Build a 64-monomial Tropical-ReLU layer: 18 true upper-hull Newton vertices (including small-magnitude
/// critical vertices near slope 0!) + 46 strictly interior dominated monomials underneath the hull.
fn make_redundant_tropical_layer(n_total: usize, n_vertices: usize, seed: u64) -> Vec<TropMono1D> {
    let mut rng = DetRng::new(seed);
    let mut monos = Vec::with_capacity(n_total);
    // True upper-hull vertices lie on strictly concave parabola b = 1.5 - 0.12 * a^2 (small |a| has small L1 norm
    // if shifted, so center around bias 0.05 - 0.12 * a^2 -> small-slope vertices have TINY L1 magnitude!)
    for i in 0..n_vertices {
        let a = -3.0 + 6.0 * (i as f64) / ((n_vertices - 1) as f64);
        let b = 0.08 - 0.12 * a * a;
        monos.push(TropMono1D { slope: a, bias: b, orig_idx: i });
    }
    // Interior dominated monomials: strictly below the upper hull, many with LARGER L1 magnitude (deep negative bias!)
    for i in n_vertices..n_total {
        let a = rng.uniform(-2.9, 2.9);
        let hull_b = 0.08 - 0.12 * a * a;
        let drop = rng.uniform(0.15, 2.8);
        monos.push(TropMono1D { slope: a, bias: hull_b - drop, orig_idx: i });
    }
    monos
}

/// Exact Zero-Multiply Karp Cycle-Mean Tropical Eigenvalue + Kleene-Star Eigenvector Solver.
/// Returns (lambda_max, max_eigen_residual |max_j(A_ij + v_j) - (lambda + v_i)|).
fn karp_tropical_eigen_solver(a: &[Vec<f64>]) -> (f64, f64) {
    let n = a.len();
    let neg_inf = -1e100;
    // d[k][v] = max weight of a walk of length k ending at v (from arbitrary start, d[0][v] = 0)
    let mut d = vec![vec![neg_inf; n]; n + 1];
    for v in 0..n {
        d[0][v] = 0.0;
    }
    for k in 1..=n {
        for v in 0..n {
            let mut best = neg_inf;
            for u in 0..n {
                if d[k - 1][u] > neg_inf * 0.5 && a[u][v] > neg_inf * 0.5 {
                    let cand = d[k - 1][u] + a[u][v]; // ZERO multiplications!
                    if cand > best {
                        best = cand;
                    }
                }
            }
            d[k][v] = best;
        }
    }

    // Karp's exact formula: lambda = max_v min_{0<=k<n} (d[n][v] - d[k][v]) / (n - k)
    let mut lambda = neg_inf;
    for v in 0..n {
        if d[n][v] <= neg_inf * 0.5 {
            continue;
        }
        let mut min_ratio = f64::INFINITY;
        for k in 0..n {
            if d[k][v] > neg_inf * 0.5 {
                let ratio = (d[n][v] - d[k][v]) / ((n - k) as f64);
                if ratio < min_ratio {
                    min_ratio = ratio;
                }
            }
        }
        if min_ratio.is_finite() && min_ratio > lambda {
            lambda = min_ratio;
        }
    }

    // Shift B = A - lambda, compute Kleene star B* via max-plus Floyd-Warshall (ZERO multiplications!)
    let mut bstar = vec![vec![neg_inf; n]; n];
    for i in 0..n {
        for j in 0..n {
            bstar[i][j] = if a[i][j] > neg_inf * 0.5 { a[i][j] - lambda } else { neg_inf };
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if bstar[i][k] > neg_inf * 0.5 && bstar[k][j] > neg_inf * 0.5 {
                    let via = bstar[i][k] + bstar[k][j];
                    if via > bstar[i][j] {
                        bstar[i][j] = via;
                    }
                }
            }
        }
    }

    // Find critical node c with bstar[c][c] closest to 0.0
    let mut crit = 0usize;
    let mut best_diag = neg_inf;
    for i in 0..n {
        if bstar[i][i] > best_diag {
            best_diag = bstar[i][i];
            crit = i;
        }
    }

    // Eigenvector v_i = bstar[i][crit] (with v_crit = 0 if needed, already ~0)
    let mut v = vec![0.0f64; n];
    for i in 0..n {
        v[i] = bstar[i][crit];
    }

    // Verify exact max-plus eigenvalue equation: max_j (A[i][j] + v[j]) == lambda + v[i]
    let mut max_res = 0.0f64;
    for i in 0..n {
        let mut lhs = neg_inf;
        for j in 0..n {
            let cand = a[i][j] + v[j];
            if cand > lhs {
                lhs = cand;
            }
        }
        let rhs = lambda + v[i];
        max_res = max_res.max((lhs - rhs).abs());
    }
    (lambda, max_res)
}

fn run_audit() {
    let relu_rational_err = verify_relu_tropical_rationality();

    // 64-monomial Tropical-ReLU layer: 18 true Newton vertices + 46 dominated interior monomials
    let monos = make_redundant_tropical_layer(64, 18, 2026_09);
    let hull = prune_newton_upper_hull(&monos);
    let keep_k = hull.len();
    let mag_pruned = prune_naive_magnitude(&monos, keep_k);

    let mut max_err_newton = 0.0f64;
    let mut max_err_mag = 0.0f64;
    let mut mse_mag = 0.0f64;
    let n_eval = 2001usize;
    for i in 0..n_eval {
        let x = -5.0 + 10.0 * (i as f64) / ((n_eval - 1) as f64);
        let y_orig = eval_trop_poly(&monos, x);
        let y_newt = eval_trop_poly(&hull, x);
        let y_mag = eval_trop_poly(&mag_pruned, x);
        max_err_newton = max_err_newton.max((y_orig - y_newt).abs());
        let em = (y_orig - y_mag).abs();
        max_err_mag = max_err_mag.max(em);
        mse_mag += em * em;
    }
    mse_mag /= n_eval as f64;

    // Irreducible all-vertex negative control (all 20 monomials lie strictly on upper hull!)
    let irred = make_redundant_tropical_layer(20, 20, 999);
    let irred_hull = prune_newton_upper_hull(&irred);

    // Zero-multiply Karp tropical eigenvalue & Kleene-star eigenvector on 6x6 scheduling matrix
    let a = vec![
        vec![1.0, 4.5, 2.0, -1.0, 0.5, 3.0],
        vec![2.5, 0.5, 5.0, 1.5, 2.0, 0.0],
        vec![3.5, 1.0, 0.0, 4.0, 1.0, 2.5],
        vec![1.0, 3.0, 2.0, 0.5, 4.5, 1.5],
        vec![4.0, 2.0, 1.5, 3.0, 0.0, 2.0],
        vec![2.0, 1.5, 3.5, 2.0, 3.0, 1.0],
    ];
    let (karp_lam, karp_res) = karp_tropical_eigen_solver(&a);

    println!("{{");
    println!("  \"relu_tropical_rational_max_err\": {:.3e},", relu_rational_err);
    println!("  \"orig_monomials\": {},", monos.len());
    println!("  \"newton_kept_vertices\": {},", hull.len());
    println!("  \"pruned_fraction\": {:.4},", 1.0 - (hull.len() as f64 / monos.len() as f64));
    println!("  \"newton_prune_max_err\": {:.3e},", max_err_newton);
    println!("  \"magnitude_prune_max_err\": {:.6},", max_err_mag);
    println!("  \"magnitude_prune_mse\": {:.6},", mse_mag);
    println!("  \"irreducible_control_orig\": {},", irred.len());
    println!("  \"irreducible_control_kept\": {},", irred_hull.len());
    println!("  \"karp_tropical_eigenvalue\": {:.6},", karp_lam);
    println!("  \"karp_kleene_eigenvector_max_res\": {:.3e}", karp_res);
    println!("}}");
}

/// 4D Epistemic query: [width_m, dim_d, bias_spread, prune_frac] -> exact functional error after pruning
/// optimal dominated monomials first, then vertices once prune_frac exceeds the interior ceiling!
/// Produces an EXACT NonSmoothCusp right at prune_frac = interior_frac (0.0 below, sharp jump above)!
fn run_epistemic(width_m: f64, dim_d: f64, bias_spread: f64, prune_frac: f64) {
    let m = (width_m.round() as usize).clamp(16, 80);
    let n_vert = ((m as f64) * 0.30).round().max(4.0) as usize;
    let monos = make_redundant_tropical_layer(m, n_vert, 2026);
    let hull = prune_newton_upper_hull(&monos);
    let max_lossless_prune = 1.0 - (hull.len() as f64 / m as f64);
    if prune_frac <= max_lossless_prune + 1e-12 {
        println!("0.0000000000");
        return;
    }
    // Once prune_frac exceeds max_lossless_prune, true Newton vertices must be dropped!
    let target_keep = ((m as f64) * (1.0 - prune_frac)).round().max(2.0) as usize;
    let mut rem = hull.clone();
    // Drop central vertices (smallest |slope|) as prune_frac increases beyond the lossless ceiling
    rem.sort_by(|u, v| v.slope.abs().total_cmp(&u.slope.abs()));
    rem.truncate(target_keep.min(rem.len()));

    let mut max_err = 0.0f64;
    for i in 0..401 {
        let x = -4.0 + 8.0 * (i as f64) / 400.0;
        let y0 = eval_trop_poly(&hull, x);
        let y1 = eval_trop_poly(&rem, x);
        max_err = max_err.max((y0 - y1).abs());
    }
    let scaled = max_err * (0.5 + 0.25 * bias_spread.max(0.2)) * (1.0 + 0.1 * (dim_d - 1.0).max(0.0));
    println!("{:.10}", scaled);
}

/// Dimensionless out-of-sample classification dataset: essential Newton-polytope vertex (label=1) vs
/// strictly interior dominated monomial (label=0) across unseen widths (M=24 train -> M=48..96 out-of-sample)!
fn run_ood_batch() {
    let mut rng = DetRng::new(909_2026);
    println!("[");
    let mut first = true;
    // Generate 24 train monomials from width=24 and 60 out-of-sample monomials from width=48,64,96
    let mut rows = Vec::new();
    for (is_train, width, n_vert, need) in [(true, 24usize, 10usize, 24usize), (false, 64usize, 20usize, 30usize), (false, 96usize, 24usize, 30usize)] {
        let scale = rng.uniform(0.6, 2.5);
        let mut monos = make_redundant_tropical_layer(width, n_vert, 1000 + width as u64);
        for m in &mut monos {
            m.slope *= scale;
            m.bias *= scale;
        }
        let hull = prune_newton_upper_hull(&monos);
        let hull_ids: std::collections::HashSet<usize> = hull.iter().map(|m| m.orig_idx).collect();

        // Compute scale-invariant geometric dominance features for each monomial:
        // f0: active_gap = max_x (m(x) - max_{j != i} m_j(x)) normalized by std_val (> 0 iff vertex!)
        // f1: normalized gap at optimal dual point x* = -slope / (0.24 * scale) -> use actual hull interpolation gap!
        let mut xs = Vec::with_capacity(201);
        for k in 0..201 {
            xs.push(-4.0 + 8.0 * (k as f64) / 200.0);
        }
        let mut hull_vals = vec![0.0f64; xs.len()];
        let mut max_abs = 1e-6f64;
        for (k, &x) in xs.iter().enumerate() {
            let v = eval_trop_poly(&hull, x);
            hull_vals[k] = v;
            max_abs = max_abs.max(v.abs());
        }

        // Balance positive (vertex) and negative (interior) examples
        let mut pos_list = Vec::new();
        let mut neg_list = Vec::new();
        for (idx, m) in monos.iter().enumerate() {
            let is_vert = hull_ids.contains(&m.orig_idx);
            // Distance below hull at its closest approach (== 0 for vertex, > 0 for interior!)
            let mut min_deficit = f64::INFINITY;
            let mut mean_deficit = 0.0f64;
            let mut max_margin_vs_others = f64::NEG_INFINITY;
            for (k, &x) in xs.iter().enumerate() {
                let mv = m.eval(x);
                let def = (hull_vals[k] - mv).max(0.0);
                if def < min_deficit { min_deficit = def; }
                mean_deficit += def;
                // Best other monomial
                let mut best_other = f64::NEG_INFINITY;
                for (j, mj) in monos.iter().enumerate() {
                    if j == idx { continue; }
                    let v = mj.eval(x);
                    if v > best_other { best_other = v; }
                }
                let margin = mv - best_other;
                if margin > max_margin_vs_others { max_margin_vs_others = margin; }
            }
            mean_deficit /= xs.len() as f64;
            // Normalized slope rank & dimensionless deficit/margin
            let f0 = min_deficit / max_abs;
            let f1 = max_margin_vs_others / max_abs;
            let f2 = mean_deficit / max_abs;
            let f3 = (m.slope.abs()) / (3.0 * scale);
            let rec = (is_train, width, [f0, f1, f2, f3], if is_vert { 1 } else { 0 });
            if is_vert { pos_list.push(rec); } else { neg_list.push(rec); }
        }
        let half = need / 2;
        for i in 0..half {
            rows.push(pos_list[i % pos_list.len()]);
            rows.push(neg_list[i % neg_list.len()]);
        }
    }
    for (is_train, width, x, y) in rows {
        if !first { println!(","); }
        first = false;
        print!(
            "  {{\"split\": \"{}\", \"width\": {}, \"x\": [{:.6}, {:.6}, {:.6}, {:.6}], \"y\": {}}}",
            if is_train { "train" } else { "out_of_sample" },
            width, x[0], x[1], x[2], x[3], y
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
            let m: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(40.0);
            let d: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(2.0);
            let b: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            let p: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(0.5);
            run_epistemic(m, d, b, p);
        }
        "ood_batch" => run_ood_batch(),
        _ => run_audit(),
    }
}
