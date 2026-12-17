// Round 11 Blind Exact Pure-Rust Oracle:
// Submodular Function Minimization (SFM), Lovasz Extension Choquet Integrals,
// Edmonds Greedy Base-Polytope Oracle & Fujishige-Wolfe Minimum-Norm-Point Algorithm
// vs Naive 1-Flip Greedy Local Search & Projected Lovasz Subgradient Descent.
// Compile: rustc -O verification/src/bin/submodular_lovasz_oracle.rs -o verification/src/bin/submodular_lovasz_oracle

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

/// Submodular Graph-Cut + Concave-Cardinality Energy (with optional supermodular perturbation `supermod_eps`):
/// F(S) = sum_{i in S} u_i + sum_{i in S, j not in S} w_{ij} + gamma * sqrt(|S|) + supermod_eps * (|S|*(|S|-1)/2)
/// Valid submodular iff w_{ij} >= 0, gamma >= 0, and supermod_eps == 0.
#[derive(Clone, Debug)]
struct SubmodCutInstance {
    n: usize,
    unary: Vec<f64>,
    weights: Vec<f64>, // symmetric n x n flat matrix
    gamma: f64,
    supermod_eps: f64,
}

impl SubmodCutInstance {
    fn eval_mask(&self, in_s: &[bool]) -> f64 {
        let mut card = 0usize;
        let mut val = 0.0;
        for i in 0..self.n {
            if in_s[i] {
                card += 1;
                val += self.unary[i];
                let row = i * self.n;
                for j in 0..self.n {
                    if !in_s[j] {
                        val += self.weights[row + j];
                    }
                }
            }
        }
        if card > 0 {
            val += self.gamma * (card as f64).sqrt();
            if self.supermod_eps != 0.0 {
                val += self.supermod_eps * ((card * (card - 1)) as f64) * 0.5;
            }
        }
        val
    }

    /// Exact Lovasz extension f_hat(x) = sum_k x_{pi(k)} * (F(S_k) - F(S_{k-1})) for descending x.
    fn eval_lovasz(&self, x: &[f64]) -> f64 {
        let mut order: Vec<usize> = (0..self.n).collect();
        order.sort_by(|&a, &b| x[b].total_cmp(&x[a]));
        let mut in_s = vec![false; self.n];
        let mut prev_f = 0.0;
        let mut acc = 0.0;
        for &idx in &order {
            in_s[idx] = true;
            let cur_f = self.eval_mask(&in_s);
            acc += x[idx] * (cur_f - prev_f);
            prev_f = cur_f;
        }
        acc
    }

    /// Exact Edmonds Greedy Algorithm in O(n log n + n^2) returning extreme base-polytope vertex
    /// q = argmin_{y in B(F)} <w, y>.
    fn edmonds_greedy(&self, w: &[f64]) -> Vec<f64> {
        let mut order: Vec<usize> = (0..self.n).collect();
        order.sort_by(|&a, &b| w[a].total_cmp(&w[b]).then_with(|| a.cmp(&b)));
        let mut in_s = vec![false; self.n];
        let mut q = vec![0.0f64; self.n];
        let mut prev_f = 0.0;
        for &idx in &order {
            in_s[idx] = true;
            let cur_f = self.eval_mask(&in_s);
            q[idx] = cur_f - prev_f;
            prev_f = cur_f;
        }
        q
    }

    /// Check diminishing returns on sampled triples; returns max violation (<= 0 iff submodular).
    fn max_submodularity_violation(&self, n_samples: usize, seed: u64) -> f64 {
        let mut rng = DetRng::new(seed);
        let mut max_v = 0.0f64;
        for _ in 0..n_samples {
            let a = (rng.next_u64() as usize) % self.n;
            let mut b = (rng.next_u64() as usize) % self.n;
            if b == a {
                b = (a + 1) % self.n;
            }
            let mut s = vec![false; self.n];
            for i in 0..self.n {
                if i != a && i != b && (rng.next_u64() & 1) == 1 {
                    s[i] = true;
                }
            }
            let f_s = self.eval_mask(&s);
            s[a] = true;
            let f_sa = self.eval_mask(&s);
            s[a] = false;
            s[b] = true;
            let f_sb = self.eval_mask(&s);
            s[a] = true;
            let f_sab = self.eval_mask(&s);
            // Submodularity requires f_sa + f_sb >= f_sab + f_s
            let viol = (f_sab + f_s) - (f_sa + f_sb);
            if viol > max_v {
                max_v = viol;
            }
        }
        max_v
    }
}

/// Build a clustered graph-cut + concave-cardinality submodular instance where tight clusters
/// trap naive 1-flip local search at empty set, while global minimum is deeply negative!
fn make_clustered_sfm_instance(n: usize, cut_w: f64, unary_bias: f64, supermod_eps: f64, seed: u64) -> SubmodCutInstance {
    let mut rng = DetRng::new(seed);
    let mut unary = vec![0.0f64; n];
    let mut weights = vec![0.0f64; n * n];

    // Cluster 0 (first n/3 nodes, at least 6 nodes): tightly coupled attractive clique with negative unary
    let c0_end = (n / 3).max(6).min(n);
    // Cluster 1 (next n/4 nodes): moderately coupled negative cluster
    let c1_end = (c0_end + (n / 4).max(4)).min(n);

    for i in 0..n {
        if i < c0_end {
            unary[i] = -2.2 * unary_bias + rng.uniform(-0.25, 0.25);
        } else if i < c1_end {
            unary[i] = -1.3 * unary_bias + rng.uniform(-0.25, 0.25);
        } else {
            unary[i] = 1.6 * unary_bias + rng.uniform(0.0, 0.8);
        }
    }

    // Strong intra-cluster edges (creates deep local-search barrier around empty set!)
    for i in 0..c0_end {
        for j in (i + 1)..c0_end {
            let w = cut_w * (0.9 + 0.3 * rng.uniform(0.0, 1.0));
            weights[i * n + j] = w;
            weights[j * n + i] = w;
        }
    }
    for i in c0_end..c1_end {
        for j in (i + 1)..c1_end {
            let w = cut_w * (0.75 + 0.25 * rng.uniform(0.0, 1.0));
            weights[i * n + j] = w;
            weights[j * n + i] = w;
        }
    }
    // Sparse weak inter-cluster edges
    for i in 0..n {
        for j in (i + 1)..n {
            if weights[i * n + j] == 0.0 && rng.uniform(0.0, 1.0) < 0.08 {
                let w = 0.08 * cut_w;
                weights[i * n + j] = w;
                weights[j * n + i] = w;
            }
        }
    }

    SubmodCutInstance {
        n,
        unary,
        weights,
        gamma: 1.2,
        supermod_eps,
    }
}

/// Solve symmetric positive-definite linear system A x = b via Gaussian elimination with partial pivoting.
fn solve_linear(a_in: &[Vec<f64>], b_in: &[f64]) -> Option<Vec<f64>> {
    let m = b_in.len();
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    for col in 0..m {
        let mut piv = col;
        let mut max_v = a[col][col].abs();
        for r in (col + 1)..m {
            if a[r][col].abs() > max_v {
                max_v = a[r][col].abs();
                piv = r;
            }
        }
        if max_v < 1e-13 {
            return None;
        }
        if piv != col {
            a.swap(col, piv);
            b.swap(col, piv);
        }
        let diag = a[col][col];
        for r in (col + 1)..m {
            let fac = a[r][col] / diag;
            for c in col..m {
                a[r][c] -= fac * a[col][c];
            }
            b[r] -= fac * b[col];
        }
    }
    let mut x = vec![0.0f64; m];
    for i in (0..m).rev() {
        let mut s = b[i];
        for j in (i + 1)..m {
            s -= a[i][j] * x[j];
        }
        x[i] = s / a[i][i];
    }
    Some(x)
}

/// Solve affine minimum-norm point in aff(S): min ||sum_i mu_i q_i||^2 s.t. sum_i mu_i = 1.
/// Equivalent KKT system: (G + reg*I) mu = eta * 1, normalized so sum(mu) = 1.
fn affine_min_norm_weights(corral: &[Vec<f64>]) -> Option<Vec<f64>> {
    let m = corral.len();
    let n = corral[0].len();
    // Solve (m+1)x(m+1) KKT system:
    // [ 2*G  1 ] [ mu  ] = [ 0 ]
    // [ 1^T  0 ] [ lam ]   [ 1 ]
    let mut kkt = vec![vec![0.0f64; m + 1]; m + 1];
    let mut rhs = vec![0.0f64; m + 1];
    for i in 0..m {
        for j in 0..m {
            let mut dot = 0.0;
            for k in 0..n {
                dot += corral[i][k] * corral[j][k];
            }
            kkt[i][j] = dot;
        }
        kkt[i][i] += 1e-12;
        kkt[i][m] = 1.0;
        kkt[m][i] = 1.0;
    }
    rhs[m] = 1.0;
    let sol = solve_linear(&kkt, &rhs)?;
    Some(sol[..m].to_vec())
}

fn dot_vec(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b.iter()).map(|(u, v)| u * v).sum()
}

/// Fujishige-Wolfe Minimum-Norm-Point (MNP) Exact Submodular Function Minimization.
/// Returns (best_primal_val, dual_lower_bound, duality_gap, n_major_iters, best_mask, y_star).
fn fujishige_wolfe_sfm(inst: &SubmodCutInstance, max_iters: usize) -> (f64, f64, f64, usize, Vec<bool>, Vec<f64>) {
    let n = inst.n;
    // Start from arbitrary vertex q0 in B(F) (e.g. w = 0)
    let q0 = inst.edmonds_greedy(&vec![0.0; n]);
    let mut corral: Vec<Vec<f64>> = vec![q0.clone()];
    let mut lambdas: Vec<f64> = vec![1.0];
    let mut x = q0;
    let mut major_iters = 0usize;

    for iter in 1..=max_iters {
        major_iters = iter;
        // Step 1: Edmonds greedy oracle minimizes <x, q> over B(F)
        let q = inst.edmonds_greedy(&x);
        let xx = dot_vec(&x, &x);
        let xq = dot_vec(&x, &q);
        // Exact Fujishige optimality condition: x^T x - x^T q <= tol
        if xx - xq <= 1e-11 * (1.0 + xx) {
            break;
        }

        // Check if q is already in corral
        let already = corral.iter().any(|v| {
            v.iter().zip(q.iter()).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max) < 1e-12
        });
        if already {
            break;
        }
        corral.push(q);
        lambdas.push(0.0);

        // Step 2: Minor cycles (project onto affine hull, drop non-positive barycentric coords)
        for _minor in 0..64 {
            let mu = match affine_min_norm_weights(&corral) {
                Some(m) => m,
                None => break,
            };
            let mut y = vec![0.0f64; n];
            for (c_idx, &w) in mu.iter().enumerate() {
                for k in 0..n {
                    y[k] += w * corral[c_idx][k];
                }
            }
            if mu.iter().all(|&w| w > 1e-12) {
                x = y;
                lambdas = mu;
                break;
            }
            // Find largest theta in [0, 1] keeping (1 - theta)*lambdas + theta*mu >= 0
            let mut theta = 1.0f64;
            for i in 0..mu.len() {
                if mu[i] <= 1e-12 && lambdas[i] > mu[i] {
                    let cand = lambdas[i] / (lambdas[i] - mu[i]);
                    if cand < theta {
                        theta = cand;
                    }
                }
            }
            let mut new_corral = Vec::new();
            let mut new_lam = Vec::new();
            let mut new_x = vec![0.0f64; n];
            for i in 0..mu.len() {
                let li = (1.0 - theta) * lambdas[i] + theta * mu[i];
                if li > 1e-12 {
                    for k in 0..n {
                        new_x[k] += li * corral[i][k];
                    }
                    new_corral.push(corral[i].clone());
                    new_lam.push(li);
                }
            }
            if new_corral.is_empty() {
                break;
            }
            let sum_l: f64 = new_lam.iter().sum();
            for l in &mut new_lam {
                *l /= sum_l;
            }
            for k in 0..n {
                new_x[k] /= sum_l;
            }
            corral = new_corral;
            lambdas = new_lam;
            x = new_x;
        }
    }

    // Exact Edmonds minimax dual lower bound: y_-(V) = sum_{i : x_i < 0} x_i
    let dual_lb: f64 = x.iter().filter(|&&v| v < 0.0).sum();

    // Sweep thresholds of x (in ascending order) to extract exact optimal discrete subset S*!
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| x[a].total_cmp(&x[b]));
    let mut mask = vec![false; n];
    let mut best_val = 0.0f64; // F(empty) = 0
    let mut best_mask = mask.clone();
    for &idx in &order {
        mask[idx] = true;
        let v = inst.eval_mask(&mask);
        if v < best_val {
            best_val = v;
            best_mask = mask.clone();
        }
    }
    let gap = (best_val - dual_lb).max(0.0);
    (best_val, dual_lb, gap, major_iters, best_mask, x)
}

/// Baseline A: Naive 1-flip greedy local search starting from empty set.
fn naive_greedy_local_search(inst: &SubmodCutInstance) -> (f64, Vec<bool>) {
    let mut mask = vec![false; inst.n];
    let mut cur_val = inst.eval_mask(&mask);
    loop {
        let mut best_i = None;
        let mut best_v = cur_val - 1e-12;
        for i in 0..inst.n {
            mask[i] = !mask[i];
            let v = inst.eval_mask(&mask);
            mask[i] = !mask[i];
            if v < best_v {
                best_v = v;
                best_i = Some(i);
            }
        }
        if let Some(i) = best_i {
            mask[i] = !mask[i];
            cur_val = best_v;
        } else {
            break;
        }
    }
    (cur_val, mask)
}

/// Baseline B: Projected Subgradient Descent on the Lovasz Extension over [0, 1]^n (fixed T steps).
fn lovasz_subgradient_descent(inst: &SubmodCutInstance, steps: usize) -> f64 {
    let n = inst.n;
    let mut x = vec![0.5f64; n];
    let mut best_f = 0.0f64;
    for t in 1..=steps {
        // Subgradient of Lovasz extension at x is Edmonds greedy vertex with descending x (i.e. ascending -x)
        let neg_x: Vec<f64> = x.iter().map(|&v| -v).collect();
        let g = inst.edmonds_greedy(&neg_x);
        // Check threshold rounding of current iterate
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by(|&a, &b| x[b].total_cmp(&x[a]));
        let mut mask = vec![false; n];
        for &idx in &order {
            mask[idx] = true;
            let fv = inst.eval_mask(&mask);
            if fv < best_f {
                best_f = fv;
            }
        }
        let gnorm = dot_vec(&g, &g).sqrt().max(1e-12);
        let eta = 0.6 / ((t as f64).sqrt() * gnorm);
        for i in 0..n {
            x[i] = (x[i] - eta * g[i]).clamp(0.0, 1.0);
        }
    }
    best_f
}

/// Exhaustive 2^n exact brute force for small n <= 16.
fn exhaustive_exact_min(inst: &SubmodCutInstance) -> f64 {
    let mut best = 0.0f64;
    let total = 1usize << inst.n;
    let mut mask = vec![false; inst.n];
    for bits in 1..total {
        for i in 0..inst.n {
            mask[i] = ((bits >> i) & 1) == 1;
        }
        let v = inst.eval_mask(&mask);
        if v < best {
            best = v;
        }
    }
    best
}

fn run_audit() {
    // 1. n = 16 exact verification against exhaustive 2^16 = 65,536 brute force!
    let inst16 = make_clustered_sfm_instance(16, 1.0, 1.0, 0.0, 11_016);
    let exact16 = exhaustive_exact_min(&inst16);
    let (mnp16, dual16, gap16, iters16, _, _) = fujishige_wolfe_sfm(&inst16, 120);
    let (greedy16, _) = naive_greedy_local_search(&inst16);
    let subg16 = lovasz_subgradient_descent(&inst16, iters16.max(15));

    // Verify Lovasz extension exact properties on inst16
    let mut rng = DetRng::new(11_2026);
    let mut corner_max_err = 0.0f64;
    for _ in 0..40 {
        let mut mask = vec![false; 16];
        let mut x = vec![0.0f64; 16];
        for i in 0..16 {
            if (rng.next_u64() & 1) == 1 {
                mask[i] = true;
                x[i] = 1.0;
            }
        }
        let err = (inst16.eval_mask(&mask) - inst16.eval_lovasz(&x)).abs();
        corner_max_err = corner_max_err.max(err);
    }
    let mut homog_max_err = 0.0f64;
    let mut conv_violations = 0usize;
    for _ in 0..100 {
        let x: Vec<f64> = (0..16).map(|_| rng.uniform(0.0, 1.0)).collect();
        let y: Vec<f64> = (0..16).map(|_| rng.uniform(0.0, 1.0)).collect();
        let alpha = rng.uniform(0.3, 3.5);
        let ax: Vec<f64> = x.iter().map(|&v| alpha * v).collect();
        homog_max_err = homog_max_err.max((inst16.eval_lovasz(&ax) - alpha * inst16.eval_lovasz(&x)).abs());
        let mid: Vec<f64> = x.iter().zip(y.iter()).map(|(a, b)| 0.5 * (a + b)).collect();
        if inst16.eval_lovasz(&mid) > 0.5 * (inst16.eval_lovasz(&x) + inst16.eval_lovasz(&y)) + 1e-11 {
            conv_violations += 1;
        }
    }

    // 2. Large-scale n = 32 and n = 64 (2^64 = 1.84e19 subsets — intractable by brute force!)
    let inst32 = make_clustered_sfm_instance(32, 0.75, 1.0, 0.0, 11_032);
    let (mnp32, dual32, gap32, iters32, _, _) = fujishige_wolfe_sfm(&inst32, 200);
    let (greedy32, _) = naive_greedy_local_search(&inst32);
    let subg32 = lovasz_subgradient_descent(&inst32, iters32.max(15));

    let inst64 = make_clustered_sfm_instance(64, 0.45, 1.0, 0.0, 11_064);
    let (mnp64, dual64, gap64, iters64, _, _) = fujishige_wolfe_sfm(&inst64, 250);
    let (greedy64, _) = naive_greedy_local_search(&inst64);
    let subg64 = lovasz_subgradient_descent(&inst64, iters64.max(15));

    // 3. Honest modular control (w_ij = 0, gamma = 0): greedy is exact in 1 pass!
    let mod_inst = SubmodCutInstance {
        n: 20,
        unary: (0..20).map(|i| if i % 2 == 0 { -1.5 } else { 1.2 }).collect(),
        weights: vec![0.0; 400],
        gamma: 0.0,
        supermod_eps: 0.0,
    };
    let (mnp_mod, _, gap_mod, _, _, _) = fujishige_wolfe_sfm(&mod_inst, 50);
    let (greedy_mod, _) = naive_greedy_local_search(&mod_inst);

    // 4. Non-submodular fail-closed check (supermod_eps = 0.5 > 0)
    let nonsub = make_clustered_sfm_instance(12, 0.5, 1.0, 0.5, 999);
    let nonsub_viol = nonsub.max_submodularity_violation(60, 123);

    println!("{{");
    println!("  \"lovasz_corner_max_err\": {:.3e},", corner_max_err);
    println!("  \"lovasz_pos_homog_max_err\": {:.3e},", homog_max_err);
    println!("  \"lovasz_midpoint_conv_violations_of_100\": {},", conv_violations);
    println!("  \"n16_exhaustive_exact\": {:.6},", exact16);
    println!("  \"n16_mnp_primal\": {:.6},", mnp16);
    println!("  \"n16_mnp_dual\": {:.6},", dual16);
    println!("  \"n16_mnp_duality_gap\": {:.3e},", gap16);
    println!("  \"n16_mnp_iters\": {},", iters16);
    println!("  \"n16_greedy_trapped_val\": {:.6},", greedy16);
    println!("  \"n16_subgrad_val\": {:.6},", subg16);
    println!("  \"n32_mnp_primal\": {:.6},", mnp32);
    println!("  \"n32_mnp_dual\": {:.6},", dual32);
    println!("  \"n32_mnp_duality_gap\": {:.3e},", gap32);
    println!("  \"n32_mnp_iters\": {},", iters32);
    println!("  \"n32_greedy_trapped_val\": {:.6},", greedy32);
    println!("  \"n32_subgrad_val\": {:.6},", subg32);
    println!("  \"n64_mnp_primal\": {:.6},", mnp64);
    println!("  \"n64_mnp_dual\": {:.6},", dual64);
    println!("  \"n64_mnp_duality_gap\": {:.3e},", gap64);
    println!("  \"n64_mnp_iters\": {},", iters64);
    println!("  \"n64_greedy_trapped_val\": {:.6},", greedy64);
    println!("  \"n64_subgrad_val\": {:.6},", subg64);
    println!("  \"modular_control_mnp_vs_greedy_diff\": {:.3e},", (mnp_mod - greedy_mod).abs());
    println!("  \"modular_control_duality_gap\": {:.3e},", gap_mod);
    println!("  \"nonsubmod_violation_detected\": {:.6}", nonsub_viol);
    println!("}}");
}

/// 4D Epistemic query: [n_elements, supermod_violation, cut_weight, unary_bias] ->
/// max Lovasz midpoint convexity breakdown error (0.0 for all supermod_violation <= 0,
/// sharp NonSmoothCusp jump the instant supermod_violation > 0!).
fn run_epistemic_4d(n_el: f64, supermod: f64, cut_w: f64, unary_b: f64) {
    let n = (n_el.round() as usize).clamp(6, 18);
    let sm = supermod.max(0.0);
    let inst = make_clustered_sfm_instance(n, cut_w.max(0.1), unary_b.max(0.2), sm, 11_404);
    let mut rng = DetRng::new(777);
    let mut max_conv_viol = 0.0f64;
    for _ in 0..80 {
        let x: Vec<f64> = (0..n).map(|_| rng.uniform(0.0, 1.0)).collect();
        let y: Vec<f64> = (0..n).map(|_| rng.uniform(0.0, 1.0)).collect();
        let mid: Vec<f64> = x.iter().zip(y.iter()).map(|(a, b)| 0.5 * (a + b)).collect();
        let v = inst.eval_lovasz(&mid) - 0.5 * (inst.eval_lovasz(&x) + inst.eval_lovasz(&y));
        if v > max_conv_viol {
            max_conv_viol = v;
        }
    }
    println!("{:.10}", max_conv_viol);
}

/// 2D Epistemic query: [supermod_violation, cut_weight] -> Lovasz convexity breakdown error.
fn run_epistemic_2d(supermod: f64, cut_w: f64) {
    run_epistemic_4d(10.0, supermod, cut_w, 1.0);
}

/// Dimensionless out-of-sample classification dataset: valid submodular (label=1) vs non-submodular/supermodular (label=0),
/// trained on n=8 ground sets and tested on out-of-sample n=14, 20, 28 ground sets!
fn run_ood_batch() {
    let mut rng = DetRng::new(1111_2026);
    println!("[");
    let mut first = true;
    for idx in 0..84 {
        let is_train = idx < 24;
        let n = if is_train { 8usize } else { 14 + (idx % 3) * 6 };
        let is_submod = (idx % 2) == 0;
        let cut_w = rng.uniform(0.4, 1.4);
        let unary_b = rng.uniform(0.6, 1.8);
        let sm = if is_submod { 0.0 } else { rng.uniform(0.18, 0.95) };
        let inst = make_clustered_sfm_instance(n, cut_w, unary_b, sm, 500 + idx as u64);

        // Compute scale-invariant dimensionless submodularity / Lovasz convexity diagnostics:
        let mut max_dr_viol = 0.0f64;
        let mut mean_dr_margin = 0.0f64;
        let mut scale = 1e-6f64;
        for _ in 0..40 {
            let a = (rng.next_u64() as usize) % n;
            let mut b = (rng.next_u64() as usize) % n;
            if b == a { b = (a + 1) % n; }
            let mut s = vec![false; n];
            for i in 0..n {
                if i != a && i != b && (rng.next_u64() & 1) == 1 { s[i] = true; }
            }
            let fs = inst.eval_mask(&s);
            s[a] = true; let fsa = inst.eval_mask(&s);
            s[a] = false; s[b] = true; let fsb = inst.eval_mask(&s);
            s[a] = true; let fsab = inst.eval_mask(&s);
            scale = scale.max(fs.abs()).max(fsa.abs()).max(fsb.abs()).max(fsab.abs());
            let viol = (fsab + fs) - (fsa + fsb); // <= 0 iff submodular!
            if viol > max_dr_viol { max_dr_viol = viol; }
            mean_dr_margin += viol;
        }
        mean_dr_margin /= 40.0;

        let mut max_lov_viol = 0.0f64;
        let mut mean_lov_gap = 0.0f64;
        for _ in 0..30 {
            let x: Vec<f64> = (0..n).map(|_| rng.uniform(0.0, 1.0)).collect();
            let y: Vec<f64> = (0..n).map(|_| rng.uniform(0.0, 1.0)).collect();
            let mid: Vec<f64> = x.iter().zip(y.iter()).map(|(u, v)| 0.5 * (u + v)).collect();
            let lv = inst.eval_lovasz(&mid) - 0.5 * (inst.eval_lovasz(&x) + inst.eval_lovasz(&y));
            if lv > max_lov_viol { max_lov_viol = lv; }
            mean_lov_gap += lv;
        }
        mean_lov_gap /= 30.0;

        let f0 = max_dr_viol / scale;
        let f1 = mean_dr_margin / scale;
        let f2 = max_lov_viol / scale;
        let f3 = mean_lov_gap / scale;
        if !first { println!(","); }
        first = false;
        print!(
            "  {{\"split\": \"{}\", \"n\": {}, \"x\": [{:.6}, {:.6}, {:.6}, {:.6}], \"y\": {}}}",
            if is_train { "train" } else { "out_of_sample" },
            n, f0, f1, f2, f3, if is_submod { 1 } else { 0 }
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
        "epistemic4" => {
            let n: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10.0);
            let sm: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.0);
            let cw: f64 = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(0.8);
            let ub: f64 = args.get(5).and_then(|s| s.parse().ok()).unwrap_or(1.0);
            run_epistemic_4d(n, sm, cw, ub);
        }
        "epistemic2" => {
            let sm: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0.0);
            let cw: f64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(0.8);
            run_epistemic_2d(sm, cw);
        }
        "ood_batch" => run_ood_batch(),
        _ => run_audit(),
    }
}
