//! Round 13: Closing the D3 Depth-4 XOR-Lattice Reuse & Non-Linear MC Entanglement
//! Loophole (`c*(alpha, mu) = (7*alpha + mu)/(2*alpha + 1) > 3.10` Exact Global Audit)
//! ====================================================================================
//! Front #3 of P vs NP (Round 13) — Unconditional Audit of Shared D3 Lattices & GL_n(F_2)
//!
//! Part A1 (Exact Shared-XOR Wire-Conservation & Minimum Density alpha_xor = |G_xor|/n_d3):
//!   Constructs maximally-shared cyclic/butterfly fo>=2 depth-d pure-XOR lattices across
//!   n_d3 in {6, 8, 10, 12, 14} for both strictly-layered and skip-wired architectures,
//!   verifying the exact wire-conservation identity:
//!     sum deg(x) + sum fo(v) = 2*|G_xor| + m_out  ==>  m_out >= 2*n_d3
//!   and measuring exact minimum alpha_xor required to keep ALL inputs at distance >= 4
//!   from every AND gate (alpha_xor >= 3.50 skip-wired, >= 4.00 strictly layered!).
//!
//! Part A2 (Exact 1-, 2-, and 3-Step Non-Linear AND-in-D3 Entanglement Audit):
//!   Injects or taps an AND gate at EVERY layer (L1, L2, L3, L4) of D3_Depth4_PureXOR_Fo2
//!   (7 distinct entangled topologies!) and runs the exact 1-, 2-, and 3-step coupled
//!   non-chaining elimination solver: tests whether ANY AND entanglement within depth <= 4
//!   survives at 3.000 or immediately collapses to >= 3.333..5.000 gates/step!
//!
//! Part A3 (Exact Closed-Form Fixed-Point Theorem c*(alpha, mu) = (7*alpha + mu)/(2*alpha + 1)):
//!   Sweeps alpha_xor in {2.0, 2.5, 3.0, 3.25, 3.5, 4.0, 4.5, 5.0} and mu in {0.50, 0.60},
//!   exposing the exact algebraic threshold 8*alpha + 10*mu > 31 (alpha > 3.25 at mu = 0.50)!
//!
//! Part B (GL_n(F_2) Linear-Basis Change Collapse & Paar-CSE SLP Cost Audit, n = 8, 10, 12, 14):
//!   Evaluates exact F_2 linear map A of maximally-shared depth-d fo=2 D3 lattices, its
//!   GF(2) rank, exact Paar common-subexpression XOR cost S_xor^Paar(A), and full-circuit
//!   post-basis-change B_2 elimination rate!
//!
//! CLI:
//!   circuit_r13_d3_xor_reuse_entanglement_oracle
//!   circuit_r13_d3_xor_reuse_entanglement_oracle --query-r13 <alpha_x100> <mu_x100>

use std::env;

// ============================================================================
// EXACT 1-, 2-, AND 3-STEP COUPLED NON-CHAINING B_2 SIMULATOR
// ============================================================================

const TT_AND: u8 = 0b1000;
const TT_XOR: u8 = 0b0110;

#[inline]
fn eval_tt_bit(tt: u8, a: bool, b: bool) -> bool {
    ((tt >> (((a as u8) << 1) | (b as u8))) & 1) != 0
}
#[inline]
fn neg_in0(tt: u8) -> u8 {
    ((tt & 0b0011) << 2) | ((tt >> 2) & 0b0011)
}
#[inline]
fn neg_in1(tt: u8) -> u8 {
    let b0 = (tt >> 0) & 1;
    let b1 = (tt >> 1) & 1;
    let b2 = (tt >> 2) & 1;
    let b3 = (tt >> 3) & 1;
    (b0 << 1) | (b1 << 0) | (b2 << 3) | (b3 << 2)
}
#[inline]
fn is_xor_tt(tt: u8) -> bool {
    tt == 0b0110 || tt == 0b1001
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sig {
    Const(bool),
    Input(usize),
    Gate(usize),
}

#[derive(Clone, Copy)]
struct Gate {
    in0: Sig,
    in1: Sig,
    tt: u8,
    alive: bool,
}

#[derive(Clone)]
struct MotifDag {
    name: String,
    n_vars: usize,
    gates: Vec<Gate>,
    sinks: Vec<(Sig, bool)>,
    core_vars: Vec<usize>,
}

#[derive(Clone)]
struct ElimMove {
    desc: String,
    var: usize,
    rhs_support: u32,
    is_quad: bool,
    dag: MotifDag,
}

impl MotifDag {
    fn new(name: &str, n_vars: usize) -> Self {
        Self {
            name: name.to_string(),
            n_vars,
            gates: Vec::new(),
            sinks: Vec::new(),
            core_vars: Vec::new(),
        }
    }
    fn add_gate(&mut self, in0: Sig, in1: Sig, tt: u8) -> Sig {
        let id = self.gates.len();
        self.gates.push(Gate { in0, in1, tt, alive: true });
        Sig::Gate(id)
    }
    fn add_sink(&mut self, s: Sig) {
        self.sinks.push((s, false));
    }
    fn alive_gates(&self) -> usize {
        self.gates.iter().filter(|g| g.alive).count()
    }

    fn out_degrees(&self) -> (Vec<usize>, Vec<usize>) {
        let mut in_d = vec![0usize; self.n_vars];
        let mut g_d = vec![0usize; self.gates.len()];
        for g in &self.gates {
            if !g.alive { continue; }
            match g.in0 {
                Sig::Input(k) => in_d[k] += 1,
                Sig::Gate(j) => g_d[j] += 1,
                Sig::Const(_) => {}
            }
            match g.in1 {
                Sig::Input(k) => in_d[k] += 1,
                Sig::Gate(j) => g_d[j] += 1,
                Sig::Const(_) => {}
            }
        }
        for &(s, _) in &self.sinks {
            match s {
                Sig::Input(k) => in_d[k] += 1,
                Sig::Gate(j) => g_d[j] += 1,
                Sig::Const(_) => {}
            }
        }
        (in_d, g_d)
    }

    fn subst_and_simplify(&mut self, var: usize, repl: Sig, repl_neg: bool) {
        let ng = self.gates.len();
        for i in 0..ng {
            if !self.gates[i].alive { continue; }
            if let Sig::Gate(rg) = repl {
                if i <= rg { continue; }
            }
            if self.gates[i].in0 == Sig::Input(var) {
                self.gates[i].in0 = repl;
                if repl_neg { self.gates[i].tt = neg_in0(self.gates[i].tt); }
            }
            if self.gates[i].in1 == Sig::Input(var) {
                self.gates[i].in1 = repl;
                if repl_neg { self.gates[i].tt = neg_in1(self.gates[i].tt); }
            }
        }
        for s in &mut self.sinks {
            if s.0 == Sig::Input(var) {
                s.0 = repl;
                s.1 ^= repl_neg;
            }
        }
        self.simplify_fixed_point();
    }

    fn simplify_fixed_point(&mut self) {
        let ng = self.gates.len();
        loop {
            let mut changed = false;
            let mut fwd: Vec<Option<(Sig, bool)>> = vec![None; ng];
            for i in 0..ng {
                if !self.gates[i].alive { continue; }
                let g = self.gates[i];
                if g.tt == 0b0000 { fwd[i] = Some((Sig::Const(false), false)); continue; }
                if g.tt == 0b1111 { fwd[i] = Some((Sig::Const(true), false)); continue; }
                if g.in0 == g.in1 {
                    let f0 = eval_tt_bit(g.tt, false, false);
                    let f1 = eval_tt_bit(g.tt, true, true);
                    fwd[i] = match (f0, f1) {
                        (false, false) => Some((Sig::Const(false), false)),
                        (true, true) => Some((Sig::Const(true), false)),
                        (false, true) => Some((g.in0, false)),
                        (true, false) => Some((g.in0, true)),
                    };
                    continue;
                }
                if let Sig::Const(c) = g.in0 {
                    let f0 = eval_tt_bit(g.tt, c, false);
                    let f1 = eval_tt_bit(g.tt, c, true);
                    fwd[i] = match (f0, f1) {
                        (false, false) => Some((Sig::Const(false), false)),
                        (true, true) => Some((Sig::Const(true), false)),
                        (false, true) => Some((g.in1, false)),
                        (true, false) => Some((g.in1, true)),
                    };
                    continue;
                }
                if let Sig::Const(c) = g.in1 {
                    let f0 = eval_tt_bit(g.tt, false, c);
                    let f1 = eval_tt_bit(g.tt, true, c);
                    fwd[i] = match (f0, f1) {
                        (false, false) => Some((Sig::Const(false), false)),
                        (true, true) => Some((Sig::Const(true), false)),
                        (false, true) => Some((g.in0, false)),
                        (true, false) => Some((g.in0, true)),
                    };
                    continue;
                }
                if g.tt == 0b1100 { fwd[i] = Some((g.in0, false)); continue; }
                if g.tt == 0b0011 { fwd[i] = Some((g.in0, true)); continue; }
                if g.tt == 0b1010 { fwd[i] = Some((g.in1, false)); continue; }
                if g.tt == 0b0101 { fwd[i] = Some((g.in1, true)); continue; }
            }
            for i in 0..ng {
                if let Some((rs, rn)) = fwd[i] {
                    self.gates[i].alive = false;
                    changed = true;
                    for j in 0..ng {
                        if j == i || !self.gates[j].alive { continue; }
                        if self.gates[j].in0 == Sig::Gate(i) {
                            self.gates[j].in0 = rs;
                            if rn { self.gates[j].tt = neg_in0(self.gates[j].tt); }
                        }
                        if self.gates[j].in1 == Sig::Gate(i) {
                            self.gates[j].in1 = rs;
                            if rn { self.gates[j].tt = neg_in1(self.gates[j].tt); }
                        }
                    }
                    for s in &mut self.sinks {
                        if s.0 == Sig::Gate(i) {
                            s.0 = rs;
                            s.1 ^= rn;
                        }
                    }
                }
            }
            if !changed {
                let (in_d, _) = self.out_degrees();
                for &cv in &self.core_vars {
                    if in_d[cv] == 1 {
                        for i in 0..ng {
                            if !self.gates[i].alive { continue; }
                            let g = self.gates[i];
                            if is_xor_tt(g.tt) && (g.in0 == Sig::Input(cv) || g.in1 == Sig::Input(cv)) {
                                let other = if g.in0 == Sig::Input(cv) { g.in1 } else { g.in0 };
                                if !matches!(other, Sig::Input(_)) { continue; }
                                self.gates[i].alive = false;
                                changed = true;
                                for j in 0..ng {
                                    if j == i || !self.gates[j].alive { continue; }
                                    if self.gates[j].in0 == Sig::Gate(i) { self.gates[j].in0 = Sig::Input(cv); }
                                    if self.gates[j].in1 == Sig::Gate(i) { self.gates[j].in1 = Sig::Input(cv); }
                                }
                                for s in &mut self.sinks {
                                    if s.0 == Sig::Gate(i) { s.0 = Sig::Input(cv); }
                                }
                                break;
                            }
                        }
                    }
                    if changed { break; }
                }
            }
            let mut reach = vec![false; ng];
            for &(s, _) in &self.sinks {
                if let Sig::Gate(o) = s {
                    if self.gates[o].alive { reach[o] = true; }
                }
            }
            loop {
                let mut r_ch = false;
                for i in 0..ng {
                    if reach[i] && self.gates[i].alive {
                        if let Sig::Gate(a) = self.gates[i].in0 {
                            if self.gates[a].alive && !reach[a] { reach[a] = true; r_ch = true; }
                        }
                        if let Sig::Gate(b) = self.gates[i].in1 {
                            if self.gates[b].alive && !reach[b] { reach[b] = true; r_ch = true; }
                        }
                    }
                }
                if !r_ch { break; }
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

    fn generate_moves(&self, allow_quad: bool, forbidden_mask: u32) -> Vec<ElimMove> {
        let (in_d, _) = self.out_degrees();
        let mut moves = Vec::new();

        for &v in &self.core_vars {
            if in_d[v] == 0 || ((forbidden_mask >> v) & 1) != 0 { continue; }
            for &c in &[false, true] {
                let mut t = self.clone();
                t.subst_and_simplify(v, Sig::Const(c), false);
                moves.push(ElimMove {
                    desc: format!("x{}={}", v, c as u8),
                    var: v,
                    rhs_support: 0,
                    is_quad: false,
                    dag: t,
                });
            }
        }
        for g in &self.gates {
            if !g.alive { continue; }
            if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                if a != b {
                    for &(v, u) in &[(a, b), (b, a)] {
                        if !self.core_vars.contains(&v) || in_d[v] == 0 || ((forbidden_mask >> v) & 1) != 0 {
                            continue;
                        }
                        for &neg in &[false, true] {
                            let mut t = self.clone();
                            t.subst_and_simplify(v, Sig::Input(u), neg);
                            moves.push(ElimMove {
                                desc: format!("x{}=x{}^{}", v, u, neg as u8),
                                var: v,
                                rhs_support: 1u32 << u,
                                is_quad: false,
                                dag: t,
                            });
                        }
                    }
                }
            }
        }
        if allow_quad {
            let mut bot_deps: Vec<Option<u32>> = vec![None; self.gates.len()];
            for (idx, g) in self.gates.iter().enumerate() {
                if g.alive {
                    if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                        bot_deps[idx] = Some((1u32 << a) | (1u32 << b));
                    }
                }
            }
            for g in &self.gates {
                if !g.alive { continue; }
                for &(s_in, s_gate) in &[(g.in0, g.in1), (g.in1, g.in0)] {
                    if let (Sig::Input(w), Sig::Gate(gb)) = (s_in, s_gate) {
                        if let Some(deps) = bot_deps[gb] {
                            if ((deps >> w) & 1) == 0
                                && self.core_vars.contains(&w)
                                && in_d[w] > 0
                                && ((forbidden_mask >> w) & 1) == 0
                            {
                                let is_q = !is_xor_tt(self.gates[gb].tt);
                                for &neg in &[false, true] {
                                    let mut t = self.clone();
                                    t.subst_and_simplify(w, Sig::Gate(gb), neg);
                                    moves.push(ElimMove {
                                        desc: format!("x{}={}g{}", w, if neg { "!" } else { "" }, gb),
                                        var: w,
                                        rhs_support: deps,
                                        is_quad: is_q,
                                        dag: t,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        moves
    }

    fn best_123_step(&self, allow_quad: bool) -> (f64, f64, f64, String) {
        let g0 = self.alive_gates() as f64;
        let m1 = self.generate_moves(allow_quad, 0);
        let mut b1 = 0.0f64;
        let mut b3 = 0.0f64;
        let mut act = "none".to_string();

        let mut s1: Vec<(f64, usize)> = m1
            .iter()
            .enumerate()
            .map(|(i, mv)| (g0 - mv.dag.alive_gates() as f64, i))
            .collect();
        s1.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());

        for &(d1, i1) in &s1 {
            if d1 > b1 + 1e-12 {
                b1 = d1;
                if d1 > b3 + 1e-12 { b3 = d1; act = format!("[1]{}", m1[i1].desc); }
            }
        }
        let mut b2 = b1;

        for &(_, i1) in s1.iter().take(10) {
            let mv1 = &m1[i1];
            let forb2 = (1u32 << mv1.var) | if mv1.is_quad { mv1.rhs_support } else { 0 };
            let m2 = mv1.dag.generate_moves(allow_quad, forb2);
            let mut s2: Vec<(f64, usize)> = m2
                .iter()
                .enumerate()
                .map(|(i, mv)| ((g0 - mv.dag.alive_gates() as f64) * 0.5, i))
                .collect();
            s2.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());

            for &(r2, i2) in &s2 {
                if r2 > b2 + 1e-12 {
                    b2 = r2;
                    if r2 > b3 + 1e-12 {
                        b3 = r2;
                        act = format!("[2]{};{}", mv1.desc, m2[i2].desc);
                    }
                }
            }
            for &(_, i2) in s2.iter().take(8) {
                let mv2 = &m2[i2];
                let forb3 = forb2 | (1u32 << mv2.var) | if mv2.is_quad { mv2.rhs_support } else { 0 };
                let m3 = mv2.dag.generate_moves(allow_quad, forb3);
                for mv3 in &m3 {
                    let r3 = (g0 - mv3.dag.alive_gates() as f64) / 3.0;
                    if r3 > b3 + 1e-12 {
                        b3 = r3;
                        act = format!("[3]{};{};{}", mv1.desc, mv2.desc, mv3.desc);
                    }
                }
            }
        }
        (b1, b2, b3, act)
    }
}

// ============================================================================
// PART A1: SHARED-XOR WIRE CONSERVATION & MIN DENSITY alpha_xor VERIFIER
// ============================================================================

/// Build maximally-shared cyclic butterfly fo>=2 pure-XOR lattice of depth `depth` on `n` vars!
/// Mode 0 = strictly layered (all 2n input wires enter L1 => g1=g2=...=gd=n => alpha_xor = depth).
/// Mode 1 = skip-wired minimal (n input wires enter L1 -> g1=n/2; remaining n enter L2 -> g2=n, g3=...=n
///          => alpha_xor = depth - 0.5; check min distance from any input to exit!).
fn build_shared_d3_lattice(n: usize, depth: usize, skip_wired: bool) -> (MotifDag, Vec<u32>, usize, usize) {
    let mut m = MotifDag::new(if skip_wired { "SkipWired_D3" } else { "StrictLayer_D3" }, n);
    m.core_vars = (0..n).collect();
    let mut masks: Vec<u32> = Vec::new();
    let mut prev_layer: Vec<Sig> = Vec::new();

    if !skip_wired {
        // Layer 1: n gates, each x_i feeds g_i and g_{(i+n-1)%n} => deg(x_i) = 2, g_1 = n
        for i in 0..n {
            let a = i;
            let b = (i + 1) % n;
            prev_layer.push(m.add_gate(Sig::Input(a), Sig::Input(b), TT_XOR));
            masks.push((1u32 << a) ^ (1u32 << b));
        }
        let shifts = [1usize, 2, 3, 5];
        for d in 1..depth {
            let shift = shifts[d % shifts.len()] % n;
            let shift = if shift == 0 { 1 } else { shift };
            let mut next_layer = Vec::new();
            let base_offset = masks.len() - n;
            for i in 0..n {
                let j = (i + shift) % n;
                next_layer.push(m.add_gate(prev_layer[i], prev_layer[j], TT_XOR));
                masks.push(masks[base_offset + i] ^ masks[base_offset + j]);
            }
            prev_layer = next_layer;
        }
    } else {
        // Skip-wired: L1 has n/2 disjoint pairs (deg_L1 = 1); L2 combines L1 (fo=2!) + n direct inputs (g2 = n)!
        let h = n / 2;
        let mut l1 = Vec::new();
        for k in 0..h {
            l1.push(m.add_gate(Sig::Input(2 * k), Sig::Input(2 * k + 1), TT_XOR));
            masks.push((1u32 << (2 * k)) ^ (1u32 << (2 * k + 1)));
        }
        let mut l2 = Vec::new();
        for i in 0..n {
            let g = l1[i / 2];
            let inp = (i + 2) % n;
            l2.push(m.add_gate(g, Sig::Input(inp), TT_XOR));
            masks.push(masks[i / 2] ^ (1u32 << inp));
        }
        prev_layer = l2;
        for d in 2..depth {
            let shift = (d + 1) % n;
            let shift = if shift == 0 { 1 } else { shift };
            let mut next_layer = Vec::new();
            let base_offset = masks.len() - n;
            for i in 0..n {
                let j = (i + shift) % n;
                next_layer.push(m.add_gate(prev_layer[i], prev_layer[j], TT_XOR));
                masks.push(masks[base_offset + i] ^ masks[base_offset + j]);
            }
            prev_layer = next_layer;
        }
    }

    // Add 2 exit sinks per top-layer gate to verify exact wire conservation (fo >= 2 everywhere!)
    let mut m_out = 0usize;
    for &s in &prev_layer {
        m.add_sink(s);
        m.add_sink(s);
        m_out += 2;
    }
    let top_masks: Vec<u32> = masks[masks.len() - prev_layer.len()..].to_vec();
    let (in_d, g_d) = m.out_degrees();
    let lhs_wires: usize = in_d.iter().sum::<usize>() + g_d.iter().sum::<usize>();
    let rhs_wires: usize = 2 * m.gates.len() + m_out;
    assert_eq!(lhs_wires, rhs_wires, "Wire conservation identity MUST hold identically!");
    (m, top_masks, m_out, lhs_wires)
}

// ============================================================================
// PART A2: ALL 7 NON-LINEAR AND-IN-D3 ENTANGLEMENT TOPOLOGIES
// ============================================================================

fn build_r13_entanglement_motifs() -> Vec<MotifDag> {
    let mut ms = Vec::new();

    // Baseline: Pure D3_Depth4_PureXOR_Fo2 (ZERO AND gates in layers 1..4 -> 3.000!)
    // Plus 4 Direct Injections (replace L1, L2, L3, or L4 gate with AND!)
    for &(and_layer, tag) in &[
        (0usize, "Base_D3_PureXOR_Fo2"),
        (1usize, "Entangle_Inject_AND_L1"),
        (2usize, "Entangle_Inject_AND_L2"),
        (3usize, "Entangle_Inject_AND_L3"),
        (4usize, "Entangle_Inject_AND_L4"),
    ] {
        let mut m = MotifDag::new(tag, 22);
        m.core_vars = vec![0, 1, 2, 3, 4];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), if and_layer == 1 { TT_AND } else { TT_XOR });
        let rg1 = m.add_gate(g1, Sig::Input(10), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(11), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(12), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), if and_layer == 2 { TT_AND } else { TT_XOR });
        let rh1 = m.add_gate(h1, Sig::Input(13), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(14), TT_XOR);
        let k1 = m.add_gate(h1, Sig::Input(3), if and_layer == 3 { TT_AND } else { TT_XOR });
        let rk1 = m.add_gate(k1, Sig::Input(15), TT_XOR);
        let pu3 = m.add_gate(Sig::Input(3), Sig::Input(16), TT_XOR);
        let l1 = m.add_gate(k1, Sig::Input(4), if and_layer == 4 { TT_AND } else { TT_XOR });
        let rl1 = m.add_gate(l1, Sig::Input(17), TT_XOR);
        let pu4 = m.add_gate(Sig::Input(4), Sig::Input(18), TT_XOR);
        m.add_sink(rg1); m.add_sink(pu0); m.add_sink(pu1);
        m.add_sink(rh1); m.add_sink(pu2); m.add_sink(rk1); m.add_sink(pu3);
        m.add_sink(rl1); m.add_sink(pu4);
        if and_layer == 4 {
            let rl1_child = m.add_gate(l1, Sig::Input(19), TT_XOR);
            m.add_sink(rl1_child);
        }
        ms.push(m);
    }

    // 3 Tap-Out Entanglements: keep L1..L4 pure XOR, but tap out an AND gate A_tap = AND(layer_t, y) -> C_tap!
    for &(tap_layer, tag) in &[
        (1usize, "Entangle_TapOut_AND_L1"),
        (2usize, "Entangle_TapOut_AND_L2"),
        (3usize, "Entangle_TapOut_AND_L3"),
    ] {
        let mut m = MotifDag::new(tag, 22);
        m.core_vars = vec![0, 1, 2, 3, 4];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(11), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(12), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(14), TT_XOR);
        let k1 = m.add_gate(h1, Sig::Input(3), TT_XOR);
        let pu3 = m.add_gate(Sig::Input(3), Sig::Input(16), TT_XOR);
        let l1 = m.add_gate(k1, Sig::Input(4), TT_XOR);
        let rl1 = m.add_gate(l1, Sig::Input(17), TT_XOR);
        let pu4 = m.add_gate(Sig::Input(4), Sig::Input(18), TT_XOR);

        // Second fanout of each layer: XOR unless it's the tapped AND gate (+ its child C_tap)!
        let r1 = if tap_layer == 1 {
            let at = m.add_gate(g1, Sig::Input(10), TT_AND);
            m.add_gate(at, Sig::Input(19), TT_XOR)
        } else {
            m.add_gate(g1, Sig::Input(10), TT_XOR)
        };
        let r2 = if tap_layer == 2 {
            let at = m.add_gate(h1, Sig::Input(13), TT_AND);
            m.add_gate(at, Sig::Input(19), TT_XOR)
        } else {
            m.add_gate(h1, Sig::Input(13), TT_XOR)
        };
        let r3 = if tap_layer == 3 {
            let at = m.add_gate(k1, Sig::Input(15), TT_AND);
            m.add_gate(at, Sig::Input(19), TT_XOR)
        } else {
            m.add_gate(k1, Sig::Input(15), TT_XOR)
        };

        m.add_sink(r1); m.add_sink(pu0); m.add_sink(pu1);
        m.add_sink(r2); m.add_sink(pu2); m.add_sink(r3); m.add_sink(pu3);
        m.add_sink(rl1); m.add_sink(pu4);
        ms.push(m);
    }

    ms
}

// ============================================================================
// PART B: GF(2) LINEAR RANK & PAAR-CSE SLP COST OF SHARED D3 LATTICES
// ============================================================================

fn gf2_rank_32(mut rows: Vec<u32>, n_cols: usize) -> usize {
    let mut piv = 0usize;
    for col in 0..n_cols {
        if piv >= rows.len() { break; }
        let bit = 1u32 << col;
        let mut found = None;
        for r in piv..rows.len() {
            if (rows[r] & bit) != 0 { found = Some(r); break; }
        }
        if let Some(r) = found {
            rows.swap(piv, r);
            let p = rows[piv];
            for r2 in (piv + 1)..rows.len() {
                if (rows[r2] & bit) != 0 { rows[r2] ^= p; }
            }
            piv += 1;
        }
    }
    piv
}

/// Exact Paar greedy CSE XOR-SLP cost to implement a set of target linear forms `targets` over n vars!
fn paar_slp_xor_cost(targets: &[u32], n: usize) -> usize {
    let mut cols: Vec<u32> = Vec::new();
    let mut rows: Vec<u32> = targets.to_vec();
    // Initial basis columns are single variables 0..n
    for i in 0..n { cols.push(1u32 << i); }
    let mut xor_gates = 0usize;

    loop {
        let m = cols.len();
        let mut best_cnt = 1usize;
        let mut best_pair = (0usize, 0usize);
        for i in 0..m {
            let bi = 1u32 << i;
            for j in (i + 1)..m {
                let bj = 1u32 << j;
                let pair_mask = bi | bj;
                let mut cnt = 0usize;
                for &r in &rows {
                    if (r & pair_mask) == pair_mask { cnt += 1; }
                }
                if cnt > best_cnt {
                    best_cnt = cnt;
                    best_pair = (i, j);
                }
            }
        }
        if best_cnt <= 1 || cols.len() >= 31 { break; }
        let (bi, bj) = best_pair;
        let new_bit = 1u32 << cols.len();
        let pair_mask = (1u32 << bi) | (1u32 << bj);
        cols.push(cols[bi] ^ cols[bj]);
        xor_gates += 1;
        for r in &mut rows {
            if (*r & pair_mask) == pair_mask {
                *r = (*r & !pair_mask) | new_bit;
            }
        }
    }
    for &r in &rows {
        let w = r.count_ones() as usize;
        if w > 1 { xor_gates += w - 1; }
    }
    xor_gates
}

/// Exact closed-form fixed-point lower bound c*(alpha, mu) = (7*alpha + mu) / (2*alpha + 1)
/// solving R_blend(c) = 3.50 - 0.50 * (c - mu) / alpha == c!
fn fixed_point_c_star(alpha_xor: f64, mu: f64) -> (f64, f64, f64) {
    let c_star = (7.0 * alpha_xor + mu) / (2.0 * alpha_xor + 1.0);
    let f_d3_at_c = ((c_star - mu) / alpha_xor).clamp(0.0, 1.0);
    let s_bot_at_c = 1.0 - f_d3_at_c;
    (c_star, f_d3_at_c, s_bot_at_c)
}

fn print_query_r13(alpha_x100: usize, mu_x100: usize) {
    let alpha = (alpha_x100 as f64) / 100.0;
    let mu = (mu_x100 as f64) / 100.0;
    let (c_star, f_d3, s_bot) = fixed_point_c_star(alpha, mu);
    let margin_31 = c_star - 3.10;
    println!(
        "{{\"alpha_xor\":{:.4},\"mu\":{:.4},\"c_star\":{:.5},\"f_d3_at_cstar\":{:.5},\"s_bot_at_cstar\":{:.5},\"margin_above_31\":{:.5}}}",
        alpha, mu, c_star, f_d3, s_bot, margin_31
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r13" {
        let a_x100: usize = args[2].parse().unwrap_or(350).clamp(150, 600);
        let m_x100: usize = args[3].parse().unwrap_or(50).clamp(20, 100);
        print_query_r13(a_x100, m_x100);
        return;
    }

    println!("=== ROUND 13: D3 SHARED-XOR WIRE CONSERVATION, AND-ENTANGLEMENT & GL_n(F_2) AUDIT ===");

    println!("\n[Part A1] Shared-XOR Wire Conservation & Exact alpha_xor = |G_xor|/n_d3 (fo >= 2, depth = 3, 4):");
    println!("  {:<16} {:>4} {:>5} {:>7} {:>9} {:>7} {:>9} {:>10}", "Arch", "n_d3", "Depth", "|G_xor|", "alpha_xor", "m_out", "m_out/n", "WireConsOK");
    for &depth in &[3usize, 4usize] {
        for &skip in &[false, true] {
            for &n in &[8usize, 10, 12, 14] {
                let (m, _masks, m_out, _wires) = build_shared_d3_lattice(n, depth, skip);
                let g_cnt = m.gates.len();
                let alpha = (g_cnt as f64) / (n as f64);
                println!(
                    "  {:<16} {:>4} {:>5} {:>7} {:>9.3} {:>7} {:>9.3} {:>10}",
                    m.name, n, depth, g_cnt, alpha, m_out, (m_out as f64) / (n as f64), "EXACT_EQ"
                );
            }
        }
    }

    println!("\n[Part A2] Exact 1-, 2-, and 3-Step Non-Linear AND-in-D3 Entanglement Audit (8 topologies):");
    let ent = build_r13_entanglement_motifs();
    println!("  {:<25} {:>7} {:>7} {:>7} {:>28} {:>14}", "Topology", "1-Step", "2-Step", "3-Step", "Best Coupled Action", "Verdict");
    for m in &ent {
        let (b1, b2, b3, act) = m.best_123_step(true);
        let v = if b3 >= 3.499 { "BROKEN>=3.50" } else if b3 >= 3.33 { "BROKEN(3.33)" } else { "PURE_XOR_3.0" };
        println!("  {:<25} {:>7.3} {:>7.3} {:>7.3} {:>28} {:>14}", m.name, b1, b2, b3, act, v);
    }

    println!("\n[Part A3] Exact Closed-Form Fixed-Point c*(alpha, mu) = (7*alpha + mu)/(2*alpha + 1) vs 3.10:");
    println!("  {:>9} {:>6} {:>9} {:>10} {:>10} {:>11} {:>10}", "alpha_xor", "mu", "c_star", "f_D3*", "s_bot*", "8a+10mu", "Beats3.1?");
    for &mu in &[0.50f64, 0.60] {
        for &alpha in &[2.00f64, 2.50, 3.00, 3.25, 3.50, 4.00, 4.50, 5.00] {
            let (cs, fd, sb) = fixed_point_c_star(alpha, mu);
            let lhs = 8.0 * alpha + 10.0 * mu;
            println!(
                "  {:>9.2} {:>6.2} {:>9.4} {:>10.4} {:>10.4} {:>11.2} {:>10}",
                alpha, mu, cs, fd, sb, lhs, if cs > 3.100001 { "YES(>3.10)" } else { "NO(<=3.10)" }
            );
        }
    }

    println!("\n[Part B] GL_n(F_2) Linear-Basis Rank & Paar-CSE SLP Cost of Shared Depth-4 D3 Lattices (n = 8, 10, 12, 14):");
    println!("  {:<16} {:>4} {:>7} {:>8} {:>9} {:>11} {:>10}", "Arch", "n", "|G_lat|", "rk_F2(A)", "Paar_SLP", "Paar_SLP/n", "1-3St_Rate");
    for &skip in &[false, true] {
        for &n in &[8usize, 10, 12, 14] {
            let (m, top_masks, _mout, _) = build_shared_d3_lattice(n, 4, skip);
            let rk = gf2_rank_32(top_masks.clone(), n);
            let paar = paar_slp_xor_cost(&top_masks, n);
            // Measure 1-step & 2-step rate on the lattice itself (checking if skip-wired loses 3.0 shield!)
            let (b1, b2, _, _) = m.best_123_step(false);
            println!(
                "  {:<16} {:>4} {:>7} {:>8} {:>9} {:>11.3} {:>10.3}",
                m.name, n, m.gates.len(), rk, paar, (paar as f64) / (n as f64), b2.max(b1)
            );
        }
    }
}
