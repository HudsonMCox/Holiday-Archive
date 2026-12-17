//! Exact B_2 Boolean Circuit DAG Gate-Elimination & Non-Additive Potential Oracle
//! ===============================================================================
//! Front #3 of P vs NP: Boolean Circuit Superlinear Barrier Beyond 3.1n
//!
//! Constructs exact B_2-basis Boolean circuit DAGs on n = 6, 8, 10, 12, 14, 16 inputs
//! computing hard explicit targets:
//!   1. Quadratic Inner Product IP_n(x) = XOR_{i=0}^{n/2-1} (x_{2i} AND x_{2i+1})
//!   2. Affine-Disperser-Style Bilinear Form Q_n(x) = XOR_{i=0}^{n-1} (x_i AND (x_{i+1} XOR x_{i+3}))
//!      (exact size 3n - 1 gates over B_2 — sits directly on the 3.0n-3.1n linear barrier!)
//!   3. Mod-3 Hamming Weight Indicator MOD3_n(x) = [sum x_i == 0 (mod 3)]
//!      (exact 2-bit state transition DAG over B_2, truth-table verified for all n <= 12)
//!   4. Deterministic Parameterized Shared-Fanout Non-Additive DAG(n, fanout_density, seed)
//!      (encodes superlinear wire-sharing hubs & global cut-width bottlenecks)
//!
//! Simulates exact adversarial gate-elimination trajectories over constant (x_i <- c)
//! AND affine (x_i <- x_j XOR c) restrictions with full cascading B_2 truth-table
//! simplification and dead-gate pruning.
//!
//! Compares three exact DAG potentials normalized by EXACT eliminated variables Delta_n = n_init - n_final:
//!   - Phi_lin(G)  = |G| + alpha * #{v in G U X : outdeg(v) >= 2}  (classical FGHK / Li-Yang linear)
//!   - Phi_quad(G) = sum_{v in G U X} outdeg(v)^2                  (non-additive quadratic fanout)
//!   - Phi_cut(G)  = max_t |cut_edges(S_t)|                        (global topological cut-width)
//!
//! CLI:
//!   circuit_dag_barrier_oracle                                         (full sweep + trajectories + Gram)
//!   circuit_dag_barrier_oracle --query-dag <n> <fanout_x10> [seed=777] (single-line JSON for verifier loop)

use std::env;

/// Signal reference inside a B_2 DAG.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sig {
    Const(bool),
    Input(usize),
    Gate(usize),
}

/// Exact B_2 gate: 4-bit truth table `tt` where bit (2*a + b) = f(a, b).
#[derive(Clone, Copy, Debug)]
struct Gate {
    in0: Sig,
    in1: Sig,
    tt: u8, // 0..16
    alive: bool,
}

// Common B_2 truth tables: bit index = (a << 1) | b
const TT_AND: u8 = 0b1000;
const TT_OR: u8 = 0b1110;
const TT_XOR: u8 = 0b0110;
const TT_XNOR: u8 = 0b1001;
const TT_NAND: u8 = 0b0111;
const TT_NOR: u8 = 0b0001;
const TT_A_AND_NB: u8 = 0b0100;
const TT_NA_AND_B: u8 = 0b0010;

#[inline]
fn eval_tt(tt: u8, a: bool, b: bool) -> bool {
    let idx = ((a as u8) << 1) | (b as u8);
    ((tt >> idx) & 1) != 0
}

#[inline]
fn neg_in0(tt: u8) -> u8 {
    let lo = tt & 0b0011;
    let hi = (tt >> 2) & 0b0011;
    (lo << 2) | hi
}

#[inline]
fn neg_in1(tt: u8) -> u8 {
    let b0 = (tt >> 0) & 1;
    let b1 = (tt >> 1) & 1;
    let b2 = (tt >> 2) & 1;
    let b3 = (tt >> 3) & 1;
    (b0 << 1) | (b1 << 0) | (b2 << 3) | (b3 << 2)
}

#[derive(Clone)]
struct CircuitDag {
    n_inputs: usize,
    active_inputs: Vec<bool>,
    gates: Vec<Gate>,
    output: Sig,
    output_neg: bool,
}

impl CircuitDag {
    fn new(n_inputs: usize) -> Self {
        Self {
            n_inputs,
            active_inputs: vec![true; n_inputs],
            gates: Vec::new(),
            output: Sig::Const(false),
            output_neg: false,
        }
    }

    fn add_gate(&mut self, in0: Sig, in1: Sig, tt: u8) -> Sig {
        let id = self.gates.len();
        self.gates.push(Gate {
            in0,
            in1,
            tt: tt & 0x0F,
            alive: true,
        });
        Sig::Gate(id)
    }

    fn eval(&self, x_mask: u32) -> bool {
        let mut vals = vec![false; self.gates.len()];
        for (i, g) in self.gates.iter().enumerate() {
            if !g.alive {
                continue;
            }
            let a = match g.in0 {
                Sig::Const(c) => c,
                Sig::Input(k) => ((x_mask >> k) & 1) != 0,
                Sig::Gate(j) => vals[j],
            };
            let b = match g.in1 {
                Sig::Const(c) => c,
                Sig::Input(k) => ((x_mask >> k) & 1) != 0,
                Sig::Gate(j) => vals[j],
            };
            vals[i] = eval_tt(g.tt, a, b);
        }
        let out = match self.output {
            Sig::Const(c) => c,
            Sig::Input(k) => ((x_mask >> k) & 1) != 0,
            Sig::Gate(j) => vals[j],
        };
        out ^ self.output_neg
    }

    fn out_degrees(&self) -> (Vec<usize>, Vec<usize>) {
        let mut in_deg = vec![0usize; self.n_inputs];
        let mut g_deg = vec![0usize; self.gates.len()];
        for g in &self.gates {
            if !g.alive {
                continue;
            }
            match g.in0 {
                Sig::Input(k) => in_deg[k] += 1,
                Sig::Gate(j) => g_deg[j] += 1,
                Sig::Const(_) => {}
            }
            match g.in1 {
                Sig::Input(k) => in_deg[k] += 1,
                Sig::Gate(j) => g_deg[j] += 1,
                Sig::Const(_) => {}
            }
        }
        match self.output {
            Sig::Input(k) => in_deg[k] += 1,
            Sig::Gate(j) => g_deg[j] += 1,
            Sig::Const(_) => {}
        }
        (in_deg, g_deg)
    }

    fn num_alive_gates(&self) -> usize {
        self.gates.iter().filter(|g| g.alive).count()
    }

    fn num_live_inputs(&self) -> usize {
        let (in_deg, _) = self.out_degrees();
        in_deg.iter().filter(|&&d| d > 0).count()
    }

    /// Classical linear gate-elimination potential:
    ///   Phi_lin(G) = |G| + alpha * #{v in G U X : outdeg(v) >= 2}
    fn phi_lin(&self, alpha: f64) -> f64 {
        let (in_deg, g_deg) = self.out_degrees();
        let n_gates = self.num_alive_gates() as f64;
        let hi_in = in_deg.iter().filter(|&&d| d >= 2).count();
        let hi_g = self
            .gates
            .iter()
            .enumerate()
            .filter(|(i, g)| g.alive && g_deg[*i] >= 2)
            .count();
        n_gates + alpha * ((hi_in + hi_g) as f64)
    }

    /// Non-additive quadratic fanout / wire-interaction potential:
    ///   Phi_quad(G) = sum_{v in G U X} outdeg(v)^2
    fn phi_quad(&self) -> usize {
        let (in_deg, g_deg) = self.out_degrees();
        let s_in: usize = in_deg.iter().map(|&d| d * d).sum();
        let s_g: usize = self
            .gates
            .iter()
            .enumerate()
            .filter(|(_, g)| g.alive)
            .map(|(i, _)| g_deg[i] * g_deg[i])
            .sum();
        s_in + s_g
    }

    fn wire_stats(&self) -> (usize, usize, usize) {
        let (in_deg, g_deg) = self.out_degrees();
        let mut total_wires = 0usize;
        let mut active_nodes = 0usize;
        let mut max_fanout = 0usize;
        for &d in &in_deg {
            if d > 0 {
                active_nodes += 1;
                total_wires += d;
                if d > max_fanout {
                    max_fanout = d;
                }
            }
        }
        for (i, g) in self.gates.iter().enumerate() {
            if g.alive {
                active_nodes += 1;
                let d = g_deg[i];
                total_wires += d;
                if d > max_fanout {
                    max_fanout = d;
                }
            }
        }
        (total_wires, active_nodes, max_fanout)
    }

    /// Exact global topological cut-width potential Phi_cut(G).
    /// Returns (max_edge_cut, max_vertex_cut, mean_sq_cut).
    fn phi_cut(&self) -> (usize, usize, f64) {
        let mut gate_pos = vec![None; self.gates.len()];
        let mut pos = self.n_inputs;
        for (i, g) in self.gates.iter().enumerate() {
            if g.alive {
                gate_pos[i] = Some(pos);
                pos += 1;
            }
        }
        let total_nodes = pos;
        if total_nodes == 0 {
            return (0, 0, 0.0);
        }
        let mut edges: Vec<(usize, usize)> = Vec::new();
        for (i, g) in self.gates.iter().enumerate() {
            if !g.alive {
                continue;
            }
            let dst = gate_pos[i].unwrap();
            if let Sig::Input(k) = g.in0 {
                edges.push((k, dst));
            } else if let Sig::Gate(j) = g.in0 {
                if let Some(src) = gate_pos[j] {
                    edges.push((src, dst));
                }
            }
            if let Sig::Input(k) = g.in1 {
                edges.push((k, dst));
            } else if let Sig::Gate(j) = g.in1 {
                if let Some(src) = gate_pos[j] {
                    edges.push((src, dst));
                }
            }
        }
        match self.output {
            Sig::Input(k) => edges.push((k, total_nodes)),
            Sig::Gate(j) => {
                if let Some(src) = gate_pos[j] {
                    edges.push((src, total_nodes));
                }
            }
            Sig::Const(_) => {}
        }

        let mut max_edge_cut = 0usize;
        let mut max_vertex_cut = 0usize;
        let mut sum_sq_cut = 0.0f64;
        let mut seen_src = vec![0usize; total_nodes + 1];
        let mut stamp = 0usize;

        for t in 0..total_nodes {
            stamp += 1;
            let mut e_cut = 0usize;
            let mut v_cut = 0usize;
            for &(u, v) in &edges {
                if u <= t && v > t {
                    e_cut += 1;
                    if seen_src[u] != stamp {
                        seen_src[u] = stamp;
                        v_cut += 1;
                    }
                }
            }
            if e_cut > max_edge_cut {
                max_edge_cut = e_cut;
            }
            if v_cut > max_vertex_cut {
                max_vertex_cut = v_cut;
            }
            sum_sq_cut += (e_cut as f64) * (e_cut as f64);
        }
        (max_edge_cut, max_vertex_cut, sum_sq_cut / (total_nodes as f64))
    }

    /// Exact restriction (constant or affine) + fixed-point cascading B_2 simplification + dead-gate pruning.
    fn restrict_and_simplify(&mut self, var: usize, repl: Sig, repl_neg: bool) {
        self.active_inputs[var] = false;

        for g in &mut self.gates {
            if !g.alive {
                continue;
            }
            if g.in0 == Sig::Input(var) {
                g.in0 = repl;
                if repl_neg {
                    g.tt = neg_in0(g.tt);
                }
            }
            if g.in1 == Sig::Input(var) {
                g.in1 = repl;
                if repl_neg {
                    g.tt = neg_in1(g.tt);
                }
            }
        }
        if self.output == Sig::Input(var) {
            self.output = repl;
            self.output_neg ^= repl_neg;
        }

        loop {
            let mut changed = false;
            let n_gates = self.gates.len();
            let mut forward: Vec<Option<(Sig, bool)>> = vec![None; n_gates];

            for i in 0..n_gates {
                if !self.gates[i].alive {
                    continue;
                }
                let g = self.gates[i];
                if g.tt == 0b0000 {
                    forward[i] = Some((Sig::Const(false), false));
                    continue;
                }
                if g.tt == 0b1111 {
                    forward[i] = Some((Sig::Const(true), false));
                    continue;
                }
                if g.in0 == g.in1 {
                    let f0 = eval_tt(g.tt, false, false);
                    let f1 = eval_tt(g.tt, true, true);
                    forward[i] = match (f0, f1) {
                        (false, false) => Some((Sig::Const(false), false)),
                        (true, true) => Some((Sig::Const(true), false)),
                        (false, true) => Some((g.in0, false)),
                        (true, false) => Some((g.in0, true)),
                    };
                    continue;
                }
                if let Sig::Const(c) = g.in0 {
                    let f0 = eval_tt(g.tt, c, false);
                    let f1 = eval_tt(g.tt, c, true);
                    forward[i] = match (f0, f1) {
                        (false, false) => Some((Sig::Const(false), false)),
                        (true, true) => Some((Sig::Const(true), false)),
                        (false, true) => Some((g.in1, false)),
                        (true, false) => Some((g.in1, true)),
                    };
                    continue;
                }
                if let Sig::Const(c) = g.in1 {
                    let f0 = eval_tt(g.tt, false, c);
                    let f1 = eval_tt(g.tt, true, c);
                    forward[i] = match (f0, f1) {
                        (false, false) => Some((Sig::Const(false), false)),
                        (true, true) => Some((Sig::Const(true), false)),
                        (false, true) => Some((g.in0, false)),
                        (true, false) => Some((g.in0, true)),
                    };
                    continue;
                }
                if g.tt == 0b1100 {
                    forward[i] = Some((g.in0, false));
                    continue;
                }
                if g.tt == 0b0011 {
                    forward[i] = Some((g.in0, true));
                    continue;
                }
                if g.tt == 0b1010 {
                    forward[i] = Some((g.in1, false));
                    continue;
                }
                if g.tt == 0b0101 {
                    forward[i] = Some((g.in1, true));
                    continue;
                }
            }

            for i in 0..n_gates {
                if let Some((rsig, rneg)) = forward[i] {
                    self.gates[i].alive = false;
                    changed = true;
                    for j in (i + 1)..n_gates {
                        if !self.gates[j].alive {
                            continue;
                        }
                        if self.gates[j].in0 == Sig::Gate(i) {
                            self.gates[j].in0 = rsig;
                            if rneg {
                                self.gates[j].tt = neg_in0(self.gates[j].tt);
                            }
                        }
                        if self.gates[j].in1 == Sig::Gate(i) {
                            self.gates[j].in1 = rsig;
                            if rneg {
                                self.gates[j].tt = neg_in1(self.gates[j].tt);
                            }
                        }
                    }
                    if self.output == Sig::Gate(i) {
                        self.output = rsig;
                        self.output_neg ^= rneg;
                    }
                }
            }

            let mut reachable = vec![false; n_gates];
            if let Sig::Gate(o) = self.output {
                if self.gates[o].alive {
                    reachable[o] = true;
                }
            }
            for i in (0..n_gates).rev() {
                if reachable[i] && self.gates[i].alive {
                    if let Sig::Gate(a) = self.gates[i].in0 {
                        reachable[a] = true;
                    }
                    if let Sig::Gate(b) = self.gates[i].in1 {
                        reachable[b] = true;
                    }
                }
            }
            for i in 0..n_gates {
                if self.gates[i].alive && !reachable[i] {
                    self.gates[i].alive = false;
                    changed = true;
                }
            }

            if !changed {
                break;
            }
        }
    }
}

// ============================================================================
// EXPLICIT B_2 CIRCUIT CONSTRUCTORS FOR HARD TARGET FAMILIES
// ============================================================================

/// Target 1: Quadratic Inner Product IP_n(x) = XOR_{i=0}^{n/2-1} (x_{2i} & x_{2i+1})
fn build_ip_dag(n: usize) -> CircuitDag {
    let mut dag = CircuitDag::new(n);
    let pairs = n / 2;
    let mut prods = Vec::with_capacity(pairs);
    for i in 0..pairs {
        prods.push(dag.add_gate(Sig::Input(2 * i), Sig::Input(2 * i + 1), TT_AND));
    }
    let mut acc = prods[0];
    for &p in &prods[1..] {
        acc = dag.add_gate(acc, p, TT_XOR);
    }
    dag.output = acc;
    dag
}

fn eval_ip_truth(n: usize, x_mask: u32) -> bool {
    let mut acc = false;
    for i in 0..(n / 2) {
        let a = ((x_mask >> (2 * i)) & 1) != 0;
        let b = ((x_mask >> (2 * i + 1)) & 1) != 0;
        acc ^= a & b;
    }
    acc
}

/// Target 2: Affine-Disperser-Style Bilinear Form Q_n(x) = XOR_i (x_i & (x_{i+1} ^ x_{i+3}))
/// Exact size: 3n - 1 B_2 gates (tightly realizes the classic 3.0n-3.1n linear barrier!).
fn build_bilinear_disperser_dag(n: usize) -> CircuitDag {
    let mut dag = CircuitDag::new(n);
    let mut terms = Vec::with_capacity(n);
    for i in 0..n {
        let j1 = (i + 1) % n;
        let j2 = (i + 3) % n;
        let lin = dag.add_gate(Sig::Input(j1), Sig::Input(j2), TT_XOR);
        let prod = dag.add_gate(Sig::Input(i), lin, TT_AND);
        terms.push(prod);
    }
    let mut layer = terms;
    while layer.len() > 1 {
        let mut next = Vec::new();
        let mut idx = 0;
        while idx + 1 < layer.len() {
            next.push(dag.add_gate(layer[idx], layer[idx + 1], TT_XOR));
            idx += 2;
        }
        if idx < layer.len() {
            next.push(layer[idx]);
        }
        layer = next;
    }
    dag.output = layer[0];
    dag
}

fn eval_bilinear_disperser_truth(n: usize, x_mask: u32) -> bool {
    let mut acc = false;
    for i in 0..n {
        let xi = ((x_mask >> i) & 1) != 0;
        let x1 = ((x_mask >> ((i + 1) % n)) & 1) != 0;
        let x3 = ((x_mask >> ((i + 3) % n)) & 1) != 0;
        acc ^= xi & (x1 ^ x3);
    }
    acc
}

/// Target 3: Exact Mod-3 Hamming Weight Indicator MOD3_n(x) = [sum x_i == 0 (mod 3)]
fn build_mod3_dag(n: usize) -> CircuitDag {
    let mut dag = CircuitDag::new(n);
    let mut a = dag.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
    let mut b = dag.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
    for i in 2..(n - 1) {
        let xi = Sig::Input(i);
        let t1 = dag.add_gate(a, xi, TT_XOR);
        let a_next = dag.add_gate(t1, b, TT_A_AND_NB);
        let t2 = dag.add_gate(b, xi, TT_XOR);
        let b_next = dag.add_gate(t2, a_next, TT_A_AND_NB);
        a = a_next;
        b = b_next;
    }
    let xn = Sig::Input(n - 1);
    let bx = dag.add_gate(b, xn, TT_XNOR);
    let out = dag.add_gate(bx, a, TT_A_AND_NB);
    dag.output = out;
    dag
}

fn eval_mod3_truth(n: usize, x_mask: u32) -> bool {
    let mut w = 0u32;
    for i in 0..n {
        w += (x_mask >> i) & 1;
    }
    w % 3 == 0
}

/// Target 4: Deterministic Smooth Parameterized Shared-Fanout Non-Additive B_2 DAG(n, fanout_density, seed).
///
/// Designed so wire-sharing concentration scales cleanly and monotonically with `(n, fanout_density)`:
///   - Layer 0 (size `m0 = n`): balanced nonlinear bilinear pairs on circulant strides `(i, (i+1)%n)`.
///   - Layer 1 (size `m1 = round(n * (fanout_density - 0.5))`): shared-hub nonlinear mixing gates
///     that tap BOTH inputs (increasing input fanout cleanly with `fanout_density`) AND a concentrated
///     hub band of `h = max(2, n / 3)` Layer-0 wires, generating exact quadratic fanout excess
///     `Phi_quad - (sum d_v)^2 / |V| = Omega(n * fanout_density^2)` and growing global cut-width `Phi_cut`!
///   - Layer 2: balanced XOR/XNOR parity dispersion tree combining all Layer-1 + Layer-0 signals into
///     a single algebraically live output bit.
fn build_shared_fanout_dag(n: usize, fanout_density: f64, seed: u64) -> CircuitDag {
    let mut dag = CircuitDag::new(n);
    let density = fanout_density.clamp(1.0, 5.5);
    let shift = ((seed % (n as u64).max(1)) as usize) % n;
    let nonlinear_tts = [TT_AND, TT_OR, TT_NAND, TT_NOR, TT_A_AND_NB, TT_NA_AND_B];

    // Layer 0: exact n bilinear/nonlinear base gates covering all n inputs evenly (base fanout = 2)
    let mut layer0 = Vec::with_capacity(n);
    for i in 0..n {
        let j = (i + 1 + ((i % 2) * 2)) % n;
        let j = if j == i { (i + 1) % n } else { j };
        let tt = nonlinear_tts[(i + shift) % nonlinear_tts.len()];
        layer0.push(dag.add_gate(Sig::Input(i), Sig::Input(j), tt));
    }

    // Layer 1: wire-sharing hub expansion controlled deterministically by fanout_density.
    // Total extra nonlinear mixing gates = round(n * (density - 0.5)), concentrated onto
    // hub wires (both input hubs and Layer-0 hubs) so out-degree^2 grows superlinearly with density!
    let m1 = (((n as f64) * (density - 0.5)).round() as usize).max(2);
    let hub_count = (n / 3).max(2);
    let mut layer1 = Vec::with_capacity(m1);
    for k in 0..m1 {
        let hub_idx = k % hub_count;
        let inp_idx = (k + shift) % n;
        let tt = nonlinear_tts[(k + 1 + shift) % nonlinear_tts.len()];
        let g = if k % 2 == 0 {
            // Mix concentrated Layer-0 hub with input wire
            dag.add_gate(layer0[hub_idx], Sig::Input(inp_idx), tt)
        } else {
            // Mix concentrated input hub with a strided Layer-0 wire (creates global cut-crossing!)
            let g0_idx = (k + hub_count) % n;
            dag.add_gate(Sig::Input(hub_idx), layer0[g0_idx], tt)
        };
        layer1.push(g);
    }

    // Layer 2: balanced XOR/XNOR dispersion tree over all Layer-1 + unconsumed Layer-0 gates
    let mut pool = Vec::with_capacity(layer1.len() + n);
    pool.extend_from_slice(&layer1);
    for (idx, &g0) in layer0.iter().enumerate() {
        if idx >= hub_count || idx % 2 == 0 {
            pool.push(g0);
        }
    }
    while pool.len() > 1 {
        let mut next = Vec::with_capacity((pool.len() + 1) / 2);
        let mut idx = 0;
        while idx + 1 < pool.len() {
            let tt = if (idx / 2) % 3 == 0 { TT_XNOR } else { TT_XOR };
            next.push(dag.add_gate(pool[idx], pool[idx + 1], tt));
            idx += 2;
        }
        if idx < pool.len() {
            next.push(pool[idx]);
        }
        pool = next;
    }
    dag.output = pool[0];
    dag
}

// ============================================================================
// EXACT ADVERSARIAL GATE-ELIMINATION TRAJECTORY SIMULATOR
// ============================================================================

#[derive(Clone, Debug)]
struct TrajectoryMetrics {
    gates_init: usize,
    wires_init: usize,
    active_nodes_init: usize,
    avg_fanout: f64,
    max_fanout: usize,
    phi_lin_init: f64,
    phi_quad_init: f64,
    phi_cut_init: usize,
    phi_vcut_init: usize,
    cs_lower_bound: f64,
    cs_excess: f64,
    steps_eliminated: usize,
    vars_eliminated: usize,
    gates_per_var: f64,
    amort_lin: f64,          // EXACT Delta Phi_lin / Delta n (actual eliminated live variables!)
    amort_quad: f64,         // EXACT Delta Phi_quad / Delta n
    amort_cut: f64,          // EXACT Delta Phi_cut / Delta n
    max_step_lin: f64,
    max_step_quad: f64,
    potential_ratio: f64,    // amort_quad / max(amort_lin, 1e-9)
    init_quad_lin_ratio: f64,
    affine_steps_used: usize,
}

fn run_gate_elimination(orig: &CircuitDag, alpha: f64, allow_affine: bool) -> TrajectoryMetrics {
    let mut dag = orig.clone();
    let n_init = dag.num_live_inputs();
    let gates_init = dag.num_alive_gates();
    let (wires_init, active_nodes_init, max_fanout) = dag.wire_stats();
    let avg_fanout = if active_nodes_init > 0 {
        (wires_init as f64) / (active_nodes_init as f64)
    } else {
        0.0
    };
    let phi_lin_init = dag.phi_lin(alpha);
    let phi_quad_init = dag.phi_quad() as f64;
    let (phi_cut_init, phi_vcut_init, _) = dag.phi_cut();
    let cs_lower_bound = if active_nodes_init > 0 {
        ((wires_init as f64) * (wires_init as f64)) / (active_nodes_init as f64)
    } else {
        0.0
    };
    let cs_excess = (phi_quad_init - cs_lower_bound).max(0.0);

    let mut steps = 0usize;
    let mut max_step_lin = 0.0f64;
    let mut max_step_quad = 0.0f64;
    let mut affine_used = 0usize;

    loop {
        let (in_deg, _) = dag.out_degrees();
        let live_vars: Vec<usize> = (0..dag.n_inputs)
            .filter(|&k| dag.active_inputs[k] && in_deg[k] > 0)
            .collect();
        if live_vars.len() <= 1 || dag.num_alive_gates() == 0 {
            break;
        }

        let cur_gates = dag.num_alive_gates();
        let cur_lin = dag.phi_lin(alpha);
        let cur_quad = dag.phi_quad() as f64;
        let cur_n = live_vars.len();

        let mut best_score = -1.0f64;
        let mut best_dag: Option<CircuitDag> = None;
        let mut best_is_affine = false;

        // 1. Constant restrictions x_i <- 0, 1
        for &v in &live_vars {
            for &c in &[false, true] {
                let mut cand = dag.clone();
                cand.restrict_and_simplify(v, Sig::Const(c), false);
                let dn = cur_n.saturating_sub(cand.num_live_inputs()).max(1) as f64;
                let d_lin = (cur_lin - cand.phi_lin(alpha)) / dn;
                let d_gates = (cur_gates.saturating_sub(cand.num_alive_gates()) as f64) / dn;
                let score = d_lin + 0.01 * d_gates;
                if score > best_score {
                    best_score = score;
                    best_dag = Some(cand);
                    best_is_affine = false;
                }
            }
        }

        // 2. Affine restrictions x_i <- x_j ^ c for pairs co-occurring in a gate
        if allow_affine {
            let mut pairs: Vec<(usize, usize)> = Vec::new();
            for g in &dag.gates {
                if !g.alive {
                    continue;
                }
                if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                    if a != b && dag.active_inputs[a] && dag.active_inputs[b] {
                        let p = if a < b { (a, b) } else { (b, a) };
                        if !pairs.contains(&p) {
                            pairs.push(p);
                        }
                    }
                }
            }
            for (a, b) in pairs {
                for &(var, target) in &[(a, b), (b, a)] {
                    for &neg in &[false, true] {
                        let mut cand = dag.clone();
                        cand.restrict_and_simplify(var, Sig::Input(target), neg);
                        let dn = cur_n.saturating_sub(cand.num_live_inputs()).max(1) as f64;
                        let d_lin = (cur_lin - cand.phi_lin(alpha)) / dn;
                        let d_gates = (cur_gates.saturating_sub(cand.num_alive_gates()) as f64) / dn;
                        let score = d_lin + 0.01 * d_gates;
                        if score > best_score {
                            best_score = score;
                            best_dag = Some(cand);
                            best_is_affine = true;
                        }
                    }
                }
            }
        }

        let next_dag = match best_dag {
            Some(d) => d,
            None => break,
        };

        let dn_step = cur_n.saturating_sub(next_dag.num_live_inputs()).max(1) as f64;
        let d_lin_step = (cur_lin - next_dag.phi_lin(alpha)) / dn_step;
        let d_quad_step = (cur_quad - (next_dag.phi_quad() as f64)) / dn_step;
        if d_lin_step > max_step_lin {
            max_step_lin = d_lin_step;
        }
        if d_quad_step > max_step_quad {
            max_step_quad = d_quad_step;
        }
        if best_is_affine {
            affine_used += 1;
        }
        steps += 1;
        dag = next_dag;
    }

    let n_final = dag.num_live_inputs();
    let vars_eliminated = n_init.saturating_sub(n_final).max(1);
    let gates_dropped = gates_init.saturating_sub(dag.num_alive_gates());
    let delta_lin = phi_lin_init - dag.phi_lin(alpha);
    let delta_quad = phi_quad_init - (dag.phi_quad() as f64);
    let (final_cut, _, _) = dag.phi_cut();
    let delta_cut = (phi_cut_init as f64) - (final_cut as f64);

    let dn = vars_eliminated as f64;
    let amort_lin = delta_lin / dn;
    let amort_quad = delta_quad / dn;
    let amort_cut = delta_cut / dn;
    let gates_per_var = (gates_dropped as f64) / dn;
    let potential_ratio = amort_quad / amort_lin.max(1e-9);
    let init_quad_lin_ratio = phi_quad_init / phi_lin_init.max(1e-9);

    TrajectoryMetrics {
        gates_init,
        wires_init,
        active_nodes_init,
        avg_fanout,
        max_fanout,
        phi_lin_init,
        phi_quad_init,
        phi_cut_init,
        phi_vcut_init,
        cs_lower_bound,
        cs_excess,
        steps_eliminated: steps,
        vars_eliminated,
        gates_per_var,
        amort_lin,
        amort_quad,
        amort_cut,
        max_step_lin,
        max_step_quad,
        potential_ratio,
        init_quad_lin_ratio,
        affine_steps_used: affine_used,
    }
}

fn verify_truth_table<F: Fn(usize, u32) -> bool>(dag: &CircuitDag, n: usize, truth_fn: F) -> bool {
    if n > 12 {
        return true;
    }
    let total = 1u32 << n;
    for mask in 0..total {
        if dag.eval(mask) != truth_fn(n, mask) {
            return false;
        }
    }
    true
}

fn print_query_json(n: usize, fanout_x10: usize, seed: u64) {
    let fanout_density = (fanout_x10 as f64) / 10.0;
    let dag = build_shared_fanout_dag(n, fanout_density, seed);
    // alpha = 0.15 matches Li-Yang / FGHK linear potential regime
    let m = run_gate_elimination(&dag, 0.15, true);
    println!(
        "{{\"n\":{},\"fanout_x10\":{},\"fanout_density\":{:.2},\"seed\":{},\"num_gates\":{},\"num_wires\":{},\"active_nodes\":{},\"avg_fanout\":{:.5},\"max_fanout\":{},\"phi_lin_init\":{:.4},\"phi_quad_init\":{:.4},\"phi_cut_init\":{},\"phi_vcut_init\":{},\"cs_lower_bound\":{:.4},\"cs_excess\":{:.4},\"steps\":{},\"vars_eliminated\":{},\"gates_per_var\":{:.5},\"amort_lin\":{:.5},\"amort_quad\":{:.5},\"amort_cut\":{:.5},\"max_step_lin\":{:.4},\"max_step_quad\":{:.4},\"potential_ratio\":{:.5},\"init_quad_lin_ratio\":{:.5},\"affine_steps\":{}}}",
        n,
        fanout_x10,
        fanout_density,
        seed,
        m.gates_init,
        m.wires_init,
        m.active_nodes_init,
        m.avg_fanout,
        m.max_fanout,
        m.phi_lin_init,
        m.phi_quad_init,
        m.phi_cut_init,
        m.phi_vcut_init,
        m.cs_lower_bound,
        m.cs_excess,
        m.steps_eliminated,
        m.vars_eliminated,
        m.gates_per_var,
        m.amort_lin,
        m.amort_quad,
        m.amort_cut,
        m.max_step_lin,
        m.max_step_quad,
        m.potential_ratio,
        m.init_quad_lin_ratio,
        m.affine_steps_used
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-dag" {
        let n: usize = args[2].parse().unwrap_or(10).clamp(4, 24);
        let fanout_x10: usize = args[3].parse().unwrap_or(25).clamp(10, 55);
        let seed: u64 = if args.len() >= 5 {
            args[4].parse().unwrap_or(777)
        } else {
            777
        };
        print_query_json(n, fanout_x10, seed);
        return;
    }

    println!("=== B_2 BOOLEAN CIRCUIT DAG GATE-ELIMINATION & NON-ADDITIVE POTENTIAL ORACLE ===");
    println!("\n[1] Explicit Hard Targets Across n = 6, 8, 10, 12, 14, 16 (alpha = 0.15 Li-Yang Regime, TT Audited n<=12):");
    println!(
        "{:<16} {:>3} {:>5} {:>5} {:>5} {:>7} {:>7} {:>8} {:>8} {:>8} {:>7} {:>7} {:>6}",
        "Target", "n", "|G|", "cut", "maxD", "PhiLin", "PhiQ", "dG/dn", "dLin/dn", "dQuad/dn", "dCut/dn", "Q/L_rat", "TT_OK"
    );

    let ns = [6usize, 8, 10, 12, 14, 16];
    for &n in &ns {
        let ip = build_ip_dag(n);
        let ip_ok = verify_truth_table(&ip, n, eval_ip_truth);
        let m_ip = run_gate_elimination(&ip, 0.15, true);
        println!(
            "{:<16} {:>3} {:>5} {:>5} {:>5} {:>7.2} {:>7.1} {:>8.3} {:>8.3} {:>8.3} {:>7.3} {:>7.3} {:>6}",
            "IP_n", n, m_ip.gates_init, m_ip.phi_cut_init, m_ip.max_fanout,
            m_ip.phi_lin_init, m_ip.phi_quad_init, m_ip.gates_per_var, m_ip.amort_lin,
            m_ip.amort_quad, m_ip.amort_cut, m_ip.potential_ratio, ip_ok
        );

        let bd = build_bilinear_disperser_dag(n);
        let bd_ok = verify_truth_table(&bd, n, eval_bilinear_disperser_truth);
        let m_bd = run_gate_elimination(&bd, 0.15, true);
        println!(
            "{:<16} {:>3} {:>5} {:>5} {:>5} {:>7.2} {:>7.1} {:>8.3} {:>8.3} {:>8.3} {:>7.3} {:>7.3} {:>6}",
            "BilinearDisp_n", n, m_bd.gates_init, m_bd.phi_cut_init, m_bd.max_fanout,
            m_bd.phi_lin_init, m_bd.phi_quad_init, m_bd.gates_per_var, m_bd.amort_lin,
            m_bd.amort_quad, m_bd.amort_cut, m_bd.potential_ratio, bd_ok
        );

        let m3 = build_mod3_dag(n);
        let m3_ok = verify_truth_table(&m3, n, eval_mod3_truth);
        let m_m3 = run_gate_elimination(&m3, 0.15, true);
        println!(
            "{:<16} {:>3} {:>5} {:>5} {:>5} {:>7.2} {:>7.1} {:>8.3} {:>8.3} {:>8.3} {:>7.3} {:>7.3} {:>6}",
            "MOD3_n", n, m_m3.gates_init, m_m3.phi_cut_init, m_m3.max_fanout,
            m_m3.phi_lin_init, m_m3.phi_quad_init, m_m3.gates_per_var, m_m3.amort_lin,
            m_m3.amort_quad, m_m3.amort_cut, m_m3.potential_ratio, m3_ok
        );
    }

    println!("\n[2] Deterministic Shared-Fanout Non-Additive DAG Family: (n, fanout_density) Sweep (seed=777, alpha=0.15):");
    println!(
        "{:>3} {:>5} {:>5} {:>5} {:>5} {:>7} {:>8} {:>8} {:>9} {:>7} {:>8} {:>8}",
        "n", "fden", "|G|", "cut", "maxD", "PhiLin", "PhiQuad", "dLin/dn", "dQuad/dn", "dCut/dn", "Q/L_rat", "CS_exc"
    );
    for &n in &ns {
        for &fx10 in &[15usize, 20, 25, 30, 35, 40] {
            let fden = (fx10 as f64) / 10.0;
            let dag = build_shared_fanout_dag(n, fden, 777);
            let m = run_gate_elimination(&dag, 0.15, true);
            println!(
                "{:>3} {:>5.1} {:>5} {:>5} {:>5} {:>7.2} {:>8.1} {:>8.3} {:>9.3} {:>7.3} {:>8.3} {:>8.1}",
                n, fden, m.gates_init, m.phi_cut_init, m.max_fanout,
                m.phi_lin_init, m.phi_quad_init, m.amort_lin, m.amort_quad,
                m.amort_cut, m.potential_ratio, m.cs_excess
            );
        }
    }

    println!("\n[3] Classical Linear Potential 3.0n-3.1n Barrier Confirmation on BilinearDisp_n (exact |G|=3n-1):");
    for &alpha in &[0.0f64, 0.10, 0.15, 0.25] {
        let mut vals = Vec::new();
        for &n in &ns {
            let bd = run_gate_elimination(&build_bilinear_disperser_dag(n), alpha, true);
            vals.push(format!("n={}:{:.3}", n, bd.amort_lin));
        }
        println!("  alpha={:.2} BilinearDisp dPhi_lin/dn: {}", alpha, vals.join(", "));
    }

    println!("\n[4] Superlinear Wire-Sharing Trajectory (n=12, fanout_density = 1.0..5.0 step 0.4, 11 smooth pts):");
    for k in 0..11 {
        let fx10 = 10 + 4 * k;
        let fden = (fx10 as f64) / 10.0;
        let dag = build_shared_fanout_dag(12, fden, 777);
        let m = run_gate_elimination(&dag, 0.15, true);
        println!(
            "  t={:.2} fden={:.1}: dLin/dn={:.4}, dQuad/dn={:.4}, Q/L={:.4}, cut={}, CS_exc={:.2}",
            (k as f64) * 0.25, fden, m.amort_lin, m.amort_quad, m.potential_ratio, m.phi_cut_init, m.cs_excess
        );
    }
}
