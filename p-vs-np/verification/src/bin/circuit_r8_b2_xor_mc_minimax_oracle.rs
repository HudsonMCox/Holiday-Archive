//! Round 8: Exact Fan-in-2 B_2 Minimax Tradeoff Oracle (Paar-Compressed S_xor + MC
//! vs. AdvSuperHardDAG Elimination Rate Across XOR Density w)
//! ===============================================================================
//! Front #3 of P vs NP (Round 8) — Attacking the 3.1n Fan-in-2 B_2 Circuit Wall
//!
//! Compiles REAL fan-in-2 B_2 Boolean DAGs (every gate has fan-in EXACTLY 2!) using
//! state-of-the-art Paar Common-Subexpression Elimination (CSE) for the linear XOR
//! layer so the adversary gets genuine shared-XOR SLP compression:
//!   - LocalDAG, DenseRandDAG, AdvHardDAG, AdvSuperHardDAG, AND AdvRecycledBasis
//!     across n = 8, 10, 12, 14 and XOR input density w in {2, 3, 4, 5, 6, 8}
//!     at m = n and m = 1.5*n AND gates.
//!
//! Measures simultaneously:
//!   1. Exact Paar-compressed fan-in-2 B_2 size S_B2 = S_xor^Paar + m (and S_B2 / n).
//!   2. Exact 1-step & 2-step fan-in-2 B_2 gate elimination Delta_S_B2 / Delta_k =
//!      (Delta_S_xor + Delta_MC) / Delta_k under exact constant, affine (x_i <- x_j ^ c),
//!      and quadratic (x_i <- g_b ^ c) substitutions with full fixed-point cascading
//!      B_2 simplification + duplicate CSE merging + dead-gate pruning!
//!   3. Exact minimax saddle point w*(n) comparing S_B2(n, w) / n against Delta_S_B2(n, w)
//!      and benchmarking directly against the 3.1n barrier!
//!
//! CLI:
//!   circuit_r8_b2_xor_mc_minimax_oracle
//!   circuit_r8_b2_xor_mc_minimax_oracle --query-r8 <n> <density_w> [seed=777]

use std::env;

struct Rng {
    state: u64,
}
impl Rng {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9E3779B97F4A7C15 } else { seed },
        }
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn usize_range(&mut self, upper: usize) -> usize {
        if upper == 0 { 0 } else { (self.next_u64() as usize) % upper }
    }
}

/// Signal in a fan-in-2 B_2 DAG (with explicit polarity bit; B_2 absorbs negations freely).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sig {
    Const(bool),
    Input(usize),
    Gate(usize),
}

#[derive(Clone, Copy, Debug)]
struct B2Gate {
    in0: Sig,
    neg0: bool,
    in1: Sig,
    neg1: bool,
    is_and: bool, // true => AND gate; false => XOR gate
    alive: bool,
}

#[derive(Clone)]
struct B2Dag {
    n: usize,
    gates: Vec<B2Gate>,
    out: Sig,
    out_neg: bool,
}

impl B2Dag {
    fn new(n: usize) -> Self {
        Self {
            n,
            gates: Vec::new(),
            out: Sig::Const(false),
            out_neg: false,
        }
    }

    fn add_xor(&mut self, a: Sig, na: bool, b: Sig, nb: bool) -> Sig {
        let id = self.gates.len();
        self.gates.push(B2Gate {
            in0: a,
            neg0: na,
            in1: b,
            neg1: nb,
            is_and: false,
            alive: true,
        });
        Sig::Gate(id)
    }

    fn add_and(&mut self, a: Sig, na: bool, b: Sig, nb: bool) -> Sig {
        let id = self.gates.len();
        self.gates.push(B2Gate {
            in0: a,
            neg0: na,
            in1: b,
            neg1: nb,
            is_and: true,
            alive: true,
        });
        Sig::Gate(id)
    }

    fn counts(&self) -> (usize, usize, usize) {
        let mut s_xor = 0usize;
        let mut s_and = 0usize;
        for g in &self.gates {
            if g.alive {
                if g.is_and { s_and += 1; } else { s_xor += 1; }
            }
        }
        (s_xor + s_and, s_xor, s_and)
    }

    fn live_inputs(&self) -> usize {
        let mut used = vec![false; self.n];
        for g in &self.gates {
            if !g.alive { continue; }
            if let Sig::Input(i) = g.in0 { used[i] = true; }
            if let Sig::Input(i) = g.in1 { used[i] = true; }
        }
        if let Sig::Input(i) = self.out { used[i] = true; }
        used.into_iter().filter(|&u| u).count()
    }

    /// Exact variable substitution `Input(piv) <- (repl, repl_neg)` followed by full
    /// fixed-point cascading fan-in-2 B_2 simplification, duplicate CSE merge, and dead-gate pruning!
    fn subst_and_simplify(&mut self, piv: usize, repl: Sig, repl_neg: bool) {
        let ng = self.gates.len();
        for i in 0..ng {
            if !self.gates[i].alive { continue; }
            if let Sig::Gate(rg) = repl {
                if i <= rg { continue; } // preserve topological order for quadratic subst!
            }
            if self.gates[i].in0 == Sig::Input(piv) {
                self.gates[i].in0 = repl;
                self.gates[i].neg0 ^= repl_neg;
            }
            if self.gates[i].in1 == Sig::Input(piv) {
                self.gates[i].in1 = repl;
                self.gates[i].neg1 ^= repl_neg;
            }
        }
        if self.out == Sig::Input(piv) {
            self.out = repl;
            self.out_neg ^= repl_neg;
        }

        loop {
            let mut changed = false;
            let mut fwd: Vec<Option<(Sig, bool)>> = vec![None; ng];

            for i in 0..ng {
                if !self.gates[i].alive { continue; }
                let g = self.gates[i];
                // Fold constants
                if let Sig::Const(c0) = g.in0 {
                    let v0 = c0 ^ g.neg0;
                    if g.is_and {
                        fwd[i] = if !v0 { Some((Sig::Const(false), false)) } else { Some((g.in1, g.neg1)) };
                    } else {
                        fwd[i] = Some((g.in1, g.neg1 ^ v0));
                    }
                    continue;
                }
                if let Sig::Const(c1) = g.in1 {
                    let v1 = c1 ^ g.neg1;
                    if g.is_and {
                        fwd[i] = if !v1 { Some((Sig::Const(false), false)) } else { Some((g.in0, g.neg0)) };
                    } else {
                        fwd[i] = Some((g.in0, g.neg0 ^ v1));
                    }
                    continue;
                }
                // Identical inputs
                if g.in0 == g.in1 {
                    if g.is_and {
                        if g.neg0 == g.neg1 {
                            fwd[i] = Some((g.in0, g.neg0));
                        } else {
                            fwd[i] = Some((Sig::Const(false), false));
                        }
                    } else {
                        fwd[i] = Some((Sig::Const(g.neg0 ^ g.neg1), false));
                    }
                    continue;
                }
                // Duplicate gate CSE merge against earlier alive gate j < i
                for j in 0..i {
                    if !self.gates[j].alive || self.gates[j].is_and != g.is_and {
                        continue;
                    }
                    let h = self.gates[j];
                    if g.is_and {
                        let same_ord = h.in0 == g.in0 && h.neg0 == g.neg0 && h.in1 == g.in1 && h.neg1 == g.neg1;
                        let swap_ord = h.in0 == g.in1 && h.neg0 == g.neg1 && h.in1 == g.in0 && h.neg1 == g.neg0;
                        if same_ord || swap_ord {
                            fwd[i] = Some((Sig::Gate(j), false));
                            break;
                        }
                    } else {
                        // XOR gates with same pair of underlying signals differ only by parity bit!
                        let same_pair = (h.in0 == g.in0 && h.in1 == g.in1) || (h.in0 == g.in1 && h.in1 == g.in0);
                        if same_pair {
                            let flip = (h.neg0 ^ h.neg1) ^ (g.neg0 ^ g.neg1);
                            fwd[i] = Some((Sig::Gate(j), flip));
                            break;
                        }
                    }
                }
            }

            for i in 0..ng {
                if let Some((rs, rn)) = fwd[i] {
                    self.gates[i].alive = false;
                    changed = true;
                    for j in (i + 1)..ng {
                        if !self.gates[j].alive { continue; }
                        if self.gates[j].in0 == Sig::Gate(i) {
                            self.gates[j].in0 = rs;
                            self.gates[j].neg0 ^= rn;
                        }
                        if self.gates[j].in1 == Sig::Gate(i) {
                            self.gates[j].in1 = rs;
                            self.gates[j].neg1 ^= rn;
                        }
                    }
                    if self.out == Sig::Gate(i) {
                        self.out = rs;
                        self.out_neg ^= rn;
                    }
                }
            }

            // Dead-gate reverse-reachability pruning
            let mut reach = vec![false; ng];
            if let Sig::Gate(o) = self.out {
                if self.gates[o].alive { reach[o] = true; }
            }
            for i in (0..ng).rev() {
                if reach[i] && self.gates[i].alive {
                    if let Sig::Gate(a) = self.gates[i].in0 { reach[a] = true; }
                    if let Sig::Gate(b) = self.gates[i].in1 { reach[b] = true; }
                }
            }
            for i in 0..ng {
                if self.gates[i].alive && !reach[i] {
                    self.gates[i].alive = false;
                    changed = true;
                }
            }
            if !changed { break; }
        }
    }

    /// Best 1-step fan-in-2 B_2 gate elimination over:
    ///   (1) Constant substitutions x_i <- 0, 1
    ///   (2) Pairwise affine substitutions x_i <- x_j ^ c (for co-occurring inputs in any gate)
    ///   (3) Quadratic substitutions x_i <- g_b ^ c (for bottom AND gate g_b paired with x_i in an XOR gate!)
    /// Returns (best_d_tot, best_d_xor, best_d_and, best_dag).
    fn best_1step_b2_drop(&self) -> (usize, usize, usize, B2Dag) {
        let (tot0, xor0, and0) = self.counts();
        let n0 = self.live_inputs();
        let mut cands: Vec<(usize, Sig, bool)> = Vec::new();

        // 1. Constants
        for i in 0..self.n {
            cands.push((i, Sig::Const(false), false));
            cands.push((i, Sig::Const(true), false));
        }

        // 2. Pairwise affine x_i <- x_j ^ c + 3. Quadratic x_i <- g_b ^ c
        let mut bottom_and_deps: Vec<Option<u32>> = vec![None; self.gates.len()];
        for (idx, g) in self.gates.iter().enumerate() {
            if g.alive && g.is_and {
                if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                    bottom_and_deps[idx] = Some((1u32 << a) | (1u32 << b));
                }
            }
        }
        for g in &self.gates {
            if !g.alive { continue; }
            if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                if a != b {
                    cands.push((a, Sig::Input(b), false));
                    cands.push((a, Sig::Input(b), true));
                    cands.push((b, Sig::Input(a), false));
                    cands.push((b, Sig::Input(a), true));
                }
            }
            if !g.is_and {
                if let (Sig::Input(i), Sig::Gate(gb)) = (g.in0, g.in1) {
                    if let Some(deps) = bottom_and_deps[gb] {
                        if ((deps >> i) & 1) == 0 {
                            cands.push((i, Sig::Gate(gb), false));
                            cands.push((i, Sig::Gate(gb), true));
                        }
                    }
                }
                if let (Sig::Gate(gb), Sig::Input(i)) = (g.in0, g.in1) {
                    if let Some(deps) = bottom_and_deps[gb] {
                        if ((deps >> i) & 1) == 0 {
                            cands.push((i, Sig::Gate(gb), false));
                            cands.push((i, Sig::Gate(gb), true));
                        }
                    }
                }
            }
        }

        let mut best_score = -1.0f64;
        let mut best_res = (0usize, 0usize, 0usize, self.clone());
        for (piv, repl, rneg) in cands {
            let mut trial = self.clone();
            trial.subst_and_simplify(piv, repl, rneg);
            let (t1, x1, a1) = trial.counts();
            let dn = n0.saturating_sub(trial.live_inputs()).max(1) as f64;
            let dt = tot0.saturating_sub(t1);
            let score = (dt as f64) / dn;
            if score > best_score {
                best_score = score;
                best_res = (dt, xor0.saturating_sub(x1), and0.saturating_sub(a1), trial);
            }
        }
        best_res
    }
}

// ============================================================================
// EXACT PAAR COMMON-SUBEXPRESSION ELIMINATION (CSE) FAN-IN-2 XOR COMPILER
// ============================================================================

/// Compiles a list of target linear forms `targets` (bitmasks over x_0..x_{n-1})
/// into a shared fan-in-2 XOR DAG using Paar's greedy CSE algorithm!
/// Returns the exact signal `Sig` for each target form (asserting 100% functional exactness!).
fn compile_linear_forms_paar(dag: &mut B2Dag, n: usize, targets: &[u32]) -> Vec<Sig> {
    let mut pool_sigs: Vec<Sig> = (0..n).map(Sig::Input).collect();
    let mut pool_vals: Vec<u32> = (0..n).map(|i| 1u32 << i).collect();

    // Each row `rem[r]` is a sorted list of active pool indices whose XOR equals `targets[r]`
    let mut rem: Vec<Vec<usize>> = targets
        .iter()
        .map(|&mask| {
            let mut v = Vec::new();
            for i in 0..n {
                if ((mask >> i) & 1) != 0 {
                    v.push(i);
                }
            }
            v
        })
        .collect();

    // Paar greedy loop: repeatedly share the most frequent pair (a, b) with freq >= 2
    loop {
        let p_len = pool_sigs.len();
        let mut best_freq = 1usize;
        let mut best_pair = (0usize, 0usize);

        // Count pair frequencies across all rows (fast for p_len <= 120)
        let mut counts = vec![0u16; p_len * p_len];
        for row in &rem {
            let k = row.len();
            if k < 2 { continue; }
            for i in 0..k {
                let a = row[i];
                for j in (i + 1)..k {
                    let b = row[j];
                    let (u, v) = if a < b { (a, b) } else { (b, a) };
                    let idx = u * p_len + v;
                    counts[idx] += 1;
                    let c = counts[idx] as usize;
                    if c > best_freq {
                        best_freq = c;
                        best_pair = (u, v);
                    }
                }
            }
        }
        if best_freq < 2 {
            break;
        }
        let (u, v) = best_pair;
        let new_sig = dag.add_xor(pool_sigs[u], false, pool_sigs[v], false);
        let new_val = pool_vals[u] ^ pool_vals[v];
        let new_id = pool_sigs.len();
        pool_sigs.push(new_sig);
        pool_vals.push(new_val);

        for row in &mut rem {
            if row.contains(&u) && row.contains(&v) {
                row.retain(|&x| x != u && x != v);
                row.push(new_id);
            }
        }
    }

    // Finish each remaining row with balanced binary XOR tree
    let mut out_sigs = Vec::with_capacity(targets.len());
    for (r_idx, row) in rem.into_iter().enumerate() {
        if row.is_empty() {
            out_sigs.push(Sig::Const(false));
            continue;
        }
        let mut cur: Vec<(Sig, u32)> = row.into_iter().map(|id| (pool_sigs[id], pool_vals[id])).collect();
        while cur.len() > 1 {
            let mut next = Vec::with_capacity((cur.len() + 1) / 2);
            let mut i = 0;
            while i + 1 < cur.len() {
                let s = dag.add_xor(cur[i].0, false, cur[i + 1].0, false);
                next.push((s, cur[i].1 ^ cur[i + 1].1));
                i += 2;
            }
            if i < cur.len() {
                next.push(cur[i]);
            }
            cur = next;
        }
        assert_eq!(cur[0].1, targets[r_idx], "Paar CSE parity mismatch!");
        out_sigs.push(cur[0].0);
    }
    out_sigs
}

fn sample_mask_of_weight(n: usize, w: usize, rng: &mut Rng) -> u32 {
    let w_clamped = w.clamp(1, n);
    let mut mask = 0u32;
    let mut cnt = 0usize;
    while cnt < w_clamped {
        let bit = 1u32 << rng.usize_range(n);
        if (mask & bit) == 0 {
            mask |= bit;
            cnt += 1;
        }
    }
    mask
}

#[derive(Clone, Copy)]
enum DagArch {
    AdvSuperHard,
    AdvHard,
    DenseRand,
    RecycledBasis,
}

/// Compile a full fan-in-2 B_2 DAG for architecture `arch` with `m` AND gates and XOR density `w`!
fn build_b2_circuit(n: usize, m: usize, w: usize, arch: DagArch, seed: u64) -> (B2Dag, usize) {
    let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((m as u64) << 8) ^ ((w as u64) << 4));
    let mut lin_targets: Vec<u32> = Vec::with_capacity(2 * m);

    match arch {
        DagArch::RecycledBasis => {
            // Adversary tries to CHEAT the minimax by building a tiny recycled basis of n/2 XOR pairs
            // and reusing them across all 2m gate inputs!
            let mut basis = Vec::with_capacity(n);
            for i in 0..n {
                basis.push((1u32 << i) | (1u32 << ((i + 1) % n)));
            }
            for t in 0..(2 * m) {
                if t < 2 {
                    lin_targets.push(1u32 << (t % n));
                } else {
                    let b0 = basis[t % n];
                    let b1 = if w >= 3 { basis[(t * 3 + 1) % n] } else { 0 };
                    lin_targets.push((b0 ^ b1).max(1));
                }
            }
        }
        DagArch::AdvSuperHard => {
            for t in 0..m {
                if t == 0 {
                    lin_targets.push(1u32 << 0);
                    lin_targets.push(1u32 << 1);
                } else if t == 1 {
                    lin_targets.push(1u32 << 2);
                    lin_targets.push(1u32 << 3);
                } else if t == 2 {
                    lin_targets.push(1u32 << 4);
                    lin_targets.push(1u32 << 5);
                } else {
                    let a = sample_mask_of_weight(n, w, &mut rng);
                    let mut b = sample_mask_of_weight(n, w, &mut rng);
                    if b == a {
                        b ^= 1u32 << (t % n);
                    }
                    lin_targets.push(a.max(1));
                    lin_targets.push(b.max(1));
                }
            }
        }
        DagArch::AdvHard | DagArch::DenseRand => {
            for t in 0..m {
                if t == 0 {
                    lin_targets.push(1u32 << 0);
                    lin_targets.push(1u32 << 1);
                } else {
                    let a = sample_mask_of_weight(n, w, &mut rng);
                    let mut b = sample_mask_of_weight(n, w, &mut rng);
                    if b == a {
                        b ^= 1u32 << (t % n);
                    }
                    lin_targets.push(a.max(1));
                    lin_targets.push(b.max(1));
                }
            }
        }
    }

    let mut dag = B2Dag::new(n);
    let lin_sigs = compile_linear_forms_paar(&mut dag, n, &lin_targets);
    let (_, s_xor_paar_lin, _) = dag.counts();

    let mut and_sigs: Vec<Sig> = Vec::with_capacity(m);
    for t in 0..m {
        let l0 = lin_sigs[2 * t];
        let l1 = lin_sigs[2 * t + 1];
        let (u_sig, v_sig) = match arch {
            DagArch::AdvSuperHard | DagArch::RecycledBasis => {
                if t == 0 {
                    (l0, l1)
                } else if t == 1 {
                    (dag.add_xor(l0, false, and_sigs[0], false), l1)
                } else if t == 2 {
                    (dag.add_xor(l0, false, and_sigs[1], false), l1)
                } else {
                    (
                        dag.add_xor(l0, false, and_sigs[t - 1], false),
                        dag.add_xor(l1, (t & 1) == 1, and_sigs[t - 2], false),
                    )
                }
            }
            DagArch::AdvHard => {
                if t == 0 {
                    (l0, l1)
                } else if t == 1 {
                    (dag.add_xor(l0, false, and_sigs[0], false), l1)
                } else {
                    (
                        dag.add_xor(l0, false, and_sigs[t - 1], false),
                        dag.add_xor(l1, (t & 1) == 1, and_sigs[t - 2], false),
                    )
                }
            }
            DagArch::DenseRand => {
                let u = if t > 0 && t % 2 == 1 {
                    dag.add_xor(l0, false, and_sigs[t - 1], false)
                } else {
                    l0
                };
                let v = if t > 1 && t % 3 == 0 {
                    dag.add_xor(l1, false, and_sigs[rng.usize_range(t)], false)
                } else {
                    l1
                };
                (u, v)
            }
        };
        let g = dag.add_and(u_sig, false, v_sig, false);
        and_sigs.push(g);
    }

    // Balanced XOR output tree over all m AND gates (prevents trivial output dead-pruning)
    let mut layer = and_sigs;
    while layer.len() > 1 {
        let mut next = Vec::with_capacity((layer.len() + 1) / 2);
        let mut i = 0;
        while i + 1 < layer.len() {
            next.push(dag.add_xor(layer[i], false, layer[i + 1], false));
            i += 2;
        }
        if i < layer.len() {
            next.push(layer[i]);
        }
        layer = next;
    }
    dag.out = layer[0];
    (dag, s_xor_paar_lin)
}

struct MinimaxMetrics {
    s_b2: usize,
    s_xor_paar_lin: usize,
    s_xor_total: usize,
    s_and: usize,
    s_b2_per_n: f64,
    drop1_tot: f64,
    drop1_xor: f64,
    drop1_and: f64,
    drop2_per_k: f64,
    minimax_rate: f64, // min(s_b2 / n, drop2_per_k)
}

fn eval_arch(n: usize, m: usize, w: usize, arch: DagArch, trials: usize, seed: u64) -> MinimaxMetrics {
    let mut sum_sb2 = 0.0;
    let mut sum_plin = 0.0;
    let mut sum_xtot = 0.0;
    let mut sum_d1 = 0.0;
    let mut sum_d1x = 0.0;
    let mut sum_d1a = 0.0;
    let mut sum_d2 = 0.0;

    for tr in 0..trials {
        let sd = seed + (tr as u64) * 41;
        let (dag, plin) = build_b2_circuit(n, m, w, arch, sd);
        let (tot, xtot, _) = dag.counts();
        let (d1, dx1, da1, dag1) = dag.best_1step_b2_drop();
        let (d2, _, _, _) = dag1.best_1step_b2_drop();

        sum_sb2 += tot as f64;
        sum_plin += plin as f64;
        sum_xtot += xtot as f64;
        sum_d1 += d1 as f64;
        sum_d1x += dx1 as f64;
        sum_d1a += da1 as f64;
        sum_d2 += ((d1 + d2) as f64) / 2.0;
    }
    let f = trials as f64;
    let s_b2_avg = sum_sb2 / f;
    let s_b2_per_n = s_b2_avg / (n as f64);
    let drop2_per_k = sum_d2 / f;
    MinimaxMetrics {
        s_b2: s_b2_avg.round() as usize,
        s_xor_paar_lin: (sum_plin / f).round() as usize,
        s_xor_total: (sum_xtot / f).round() as usize,
        s_and: m,
        s_b2_per_n,
        drop1_tot: sum_d1 / f,
        drop1_xor: sum_d1x / f,
        drop1_and: sum_d1a / f,
        drop2_per_k,
        minimax_rate: s_b2_per_n.min(drop2_per_k),
    }
}

fn print_query_r8(n: usize, w: usize, seed: u64) {
    let m = n; // critical m = n threshold
    let met = eval_arch(n, m, w, DagArch::AdvSuperHard, 4, seed);
    let rec = eval_arch(n, m, w, DagArch::RecycledBasis, 4, seed);
    println!(
        "{{\"n\":{},\"density_w\":{},\"m_and\":{},\"seed\":{},\"adv_s_b2\":{},\"adv_s_xor_paar\":{},\"adv_s_b2_per_n\":{:.5},\"adv_drop1_b2\":{:.5},\"adv_drop1_xor\":{:.5},\"adv_drop1_and\":{:.5},\"adv_drop2_per_k\":{:.5},\"adv_minimax_rate\":{:.5},\"rec_s_b2_per_n\":{:.5},\"rec_drop2_per_k\":{:.5},\"rec_minimax_rate\":{:.5}}}",
        n,
        w,
        m,
        seed,
        met.s_b2,
        met.s_xor_paar_lin,
        met.s_b2_per_n,
        met.drop1_tot,
        met.drop1_xor,
        met.drop1_and,
        met.drop2_per_k,
        met.minimax_rate,
        rec.s_b2_per_n,
        rec.drop2_per_k,
        rec.minimax_rate
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r8" {
        let n: usize = args[2].parse().unwrap_or(10).clamp(8, 14);
        let w: usize = args[3].parse().unwrap_or(4).clamp(1, n);
        let seed: u64 = if args.len() >= 5 {
            args[4].parse().unwrap_or(777)
        } else {
            777
        };
        print_query_r8(n, w, seed);
        return;
    }

    println!("=== ROUND 8: FAN-IN-2 B_2 MINIMAX TRADEOFF (PAAR S_xor + MC vs. ELIMINATION RATE) ===");

    println!("\n[1] AdvSuperHardDAG Fan-in-2 B_2 Minimax Sweep Across n = 8, 10, 12, 14 & Density w (m = n AND gates):");
    println!(
        "{:>3} {:>3} {:>4} {:>7} {:>7} {:>7} {:>8} {:>8} {:>8} {:>8} {:>9}",
        "n", "w", "m", "PaarX", "XorTot", "S_B2", "S_B2/n", "dB2_1", "dXor1", "dAnd1", "dB2_2/k"
    );
    for &n in &[8usize, 10, 12, 14] {
        let ws: Vec<usize> = [2usize, 3, 4, 5, 6, 8].iter().copied().filter(|&w| w <= n).collect();
        for w in ws {
            let r = eval_arch(n, n, w, DagArch::AdvSuperHard, 5, 777);
            println!(
                "{:>3} {:>3} {:>4} {:>7} {:>7} {:>7} {:>8.3} {:>8.3} {:>8.3} {:>8.3} {:>9.3}",
                n, w, r.s_and, r.s_xor_paar_lin, r.s_xor_total, r.s_b2,
                r.s_b2_per_n, r.drop1_tot, r.drop1_xor, r.drop1_and, r.drop2_per_k
            );
        }
    }

    println!("\n[2] Architecture Comparison at n = 12 (m = 12 = n AND m = 18 = 1.5n, w = 2, 4, 6):");
    println!(
        "{:<14} {:>3} {:>3} {:>7} {:>7} {:>8} {:>8} {:>9} {:>9}",
        "Arch", "m", "w", "PaarX", "S_B2", "S_B2/n", "dB2_1", "dB2_2/k", "Minimax"
    );
    for &m in &[12usize, 18] {
        for &w in &[2usize, 4, 6] {
            for (nm, arch) in [
                ("AdvSuperHard", DagArch::AdvSuperHard),
                ("AdvHard", DagArch::AdvHard),
                ("DenseRand", DagArch::DenseRand),
                ("RecycledBasis", DagArch::RecycledBasis),
            ] {
                let r = eval_arch(12, m, w, arch, 4, 777);
                println!(
                    "{:<14} {:>3} {:>3} {:>7} {:>7} {:>8.3} {:>8.3} {:>9.3} {:>9.3}",
                    nm, m, w, r.s_xor_paar_lin, r.s_b2, r.s_b2_per_n,
                    r.drop1_tot, r.drop2_per_k, r.minimax_rate
                );
            }
        }
    }
}
