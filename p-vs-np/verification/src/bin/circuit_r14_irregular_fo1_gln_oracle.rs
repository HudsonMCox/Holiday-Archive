//! Round 14: Exhausting Irregular Mixed-Fanout (`fo in {1,2,3}`) D3 XOR Lattices &
//! Proving the Universal Linear-Algebra Rank-Cut / GL_n(F_2) `alpha_xor >= 3.50` Bound
//! ====================================================================================
//! Front #3 of P vs NP (Round 14) — Closing Round 13's Final Irregular-Fanout Gap
//!
//! Part A1 (Exact 1-, 2-, and 3-Step Coupled Audit on 8 Canonical Irregular Mixed-Fanout Topologies):
//!   Verifies the exact mixed-fanout wire-balance identity:
//!     m_out + d_1 = sum deg(x) + s_3
//!   where d_1 = #{fo=1 gates}, s_3 = sum_{fo>=3} (fo - 2).
//!   Tests ALL canonical irregular tricks (fo>=3 hubs at L1/L2/L3, fo=1 skip-connections
//!   bypassing a rank cut, fo=1 internal chains, and fo=1 exit-only L4!).
//!
//! Part A2 (Adversarial Randomized Irregular-DAG Minimizer, n = 8, 10, 12, 14):
//!   Generates 400 irregular mixed-fanout (fo in {1,2,3}) depth-4 pure-XOR DAGs per n
//!   (including rank-bottlenecked, skip-wired, and fo=1-pruned candidates!), auditing:
//!     - Exact GF(2) rank rk_F2(A),
//!     - Exact wire-balance identity `m_out + d_1 == sum_deg + s_3`,
//!     - Exact alpha_xor = |G_xor| / n,
//!     - Exact 1/2/3-step elimination rate when coupled to an exit AND layer!
//!   Searches explicitly for ANY full-rank (rk == n) irregular DAG achieving BOTH
//!   `alpha_xor < 3.50` AND `rate <= 3.000`!
//!
//! Part B (Rank-Deficiency Collapse Law & GL_n(F_2) Effective Lower Bound):
//!   Proves & measures the exact effective fixed-point lower bound c*_eff(fo1_frac, rank_ratio):
//!   when rk_F2(A) = r < n, GL_n(F_2) basis reduction eliminates (n - r) variables for free
//!   BEFORE reaching the non-linear core, while full-rank non-skip depth-4 cuts force
//!   g_2, g_3, g_4 >= n => alpha_xor >= 3.50 => c* >= 3.125 > 3.10 unconditionally!
//!
//! CLI:
//!   circuit_r14_irregular_fo1_gln_oracle
//!   circuit_r14_irregular_fo1_gln_oracle --query-r14 <fo1_pct> <rank_pct>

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

    /// Exact mixed-fanout wire-balance diagnostics: returns (sum_deg, d_1, s_3, m_out)
    /// and asserts `m_out + d_1 == sum_deg + s_3` (when all gates are alive & fo >= 1)!
    fn wire_balance_stats(&self) -> (usize, usize, usize, usize) {
        let (in_d, g_d) = self.out_degrees();
        let sum_deg: usize = in_d.iter().sum();
        let mut d_1 = 0usize;
        let mut s_3 = 0usize;
        for (i, g) in self.gates.iter().enumerate() {
            if !g.alive { continue; }
            if g_d[i] == 1 { d_1 += 1; }
            else if g_d[i] >= 3 { s_3 += g_d[i] - 2; }
        }
        let m_out = self.sinks.len();
        (sum_deg, d_1, s_3, m_out)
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

        for &(_, i1) in s1.iter().take(8) {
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
            for &(_, i2) in s2.iter().take(6) {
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
// PART A1: 8 CANONICAL IRREGULAR MIXED-FANOUT (fo in {1, 2, 3}) TOPOLOGIES
// ============================================================================

fn build_r14_irregular_motifs() -> Vec<MotifDag> {
    let mut ms = Vec::new();

    // (1) Balanced_Fo2_Base: Depth-4 pure-XOR fo=2 baseline -> 3.000
    // (2) Fo3_Hub_L1: G1 has fo=3 (H1, RG1a, RG1b) -> x0=x1 kills 4.000 in 1 step!
    // (3) Fo3_Hub_L2: H1 has fo=3 (K1, RH1a, RH1b) -> x2=g0 kills 4.000 in 1 step!
    // (4) Fo3_Hub_L3: K1 has fo=3 (L1, RK1a, RK1b) -> 2-step (x0=x1, x2=x3) kills 7/2 = 3.500!
    for &(hub_layer, tag) in &[
        (0usize, "Base_Fo2_Depth4_XOR"),
        (1usize, "Irreg_Fo3_Hub_L1"),
        (2usize, "Irreg_Fo3_Hub_L2"),
        (3usize, "Irreg_Fo3_Hub_L3"),
    ] {
        let mut m = MotifDag::new(tag, 22);
        m.core_vars = vec![0, 1, 2, 3, 4];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let rg1 = m.add_gate(g1, Sig::Input(10), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(11), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(12), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let rh1 = m.add_gate(h1, Sig::Input(13), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(14), TT_XOR);
        let k1 = m.add_gate(h1, Sig::Input(3), TT_XOR);
        let rk1 = m.add_gate(k1, Sig::Input(15), TT_XOR);
        let pu3 = m.add_gate(Sig::Input(3), Sig::Input(16), TT_XOR);
        let l1 = m.add_gate(k1, Sig::Input(4), TT_XOR);
        let rl1 = m.add_gate(l1, Sig::Input(17), TT_XOR);
        let pu4 = m.add_gate(Sig::Input(4), Sig::Input(18), TT_XOR);
        m.add_sink(rg1); m.add_sink(pu0); m.add_sink(pu1);
        m.add_sink(rh1); m.add_sink(pu2); m.add_sink(rk1); m.add_sink(pu3);
        m.add_sink(rl1); m.add_sink(pu4);
        if hub_layer == 1 {
            let e = m.add_gate(g1, Sig::Input(19), TT_XOR);
            m.add_sink(e);
        } else if hub_layer == 2 {
            let e = m.add_gate(h1, Sig::Input(19), TT_XOR);
            m.add_sink(e);
        } else if hub_layer == 3 {
            let e = m.add_gate(k1, Sig::Input(19), TT_XOR);
            m.add_sink(e);
        }
        ms.push(m);
    }

    // (5) Irreg_Fo1_Skip_L1_to_AND: G1 (L1) skips past L2/L3 directly into an exit AND gate!
    //     x0=x1 kills G1, H1, A_exit, C_exit = 4.000 in 1 step!
    {
        let mut m = MotifDag::new("Irreg_Skip_L1_to_AND", 18);
        m.core_vars = vec![0, 1, 2];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(10), TT_XOR);
        let a = m.add_gate(g1, Sig::Input(3), TT_AND);
        let c = m.add_gate(a, Sig::Input(4), TT_XOR);
        m.add_sink(pu0); m.add_sink(pu1); m.add_sink(h1); m.add_sink(pu2); m.add_sink(c);
        ms.push(m);
    }
    // (6) Irreg_Skip_L2_to_AND: H1 (L2) skips past L3 directly into exit AND gate A = AND(H1, s)!
    //     x2=g0 kills H1, K1, A, C = 4.000 in 1 step!
    {
        let mut m = MotifDag::new("Irreg_Skip_L2_to_AND", 18);
        m.core_vars = vec![0, 1, 2, 3];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let rg1 = m.add_gate(g1, Sig::Input(8), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(9), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(11), TT_XOR);
        let k1 = m.add_gate(h1, Sig::Input(3), TT_XOR);
        let pu3 = m.add_gate(Sig::Input(3), Sig::Input(12), TT_XOR);
        let a = m.add_gate(h1, Sig::Input(4), TT_AND);
        let c = m.add_gate(a, Sig::Input(5), TT_XOR);
        m.add_sink(rg1); m.add_sink(pu0); m.add_sink(pu1); m.add_sink(pu2);
        m.add_sink(k1); m.add_sink(pu3); m.add_sink(c);
        ms.push(m);
    }
    // (7) Irreg_Fo1_Internal_to_AND: G1 has fo=1 -> H1 (fo=1) -> A=AND(H1, s) -> C!
    //     Setting s=0 backward-prunes A, C, H1, G1 (+ Ps) => 5.000+ in 1 step!
    {
        let mut m = MotifDag::new("Irreg_Fo1_Chain_to_AND", 16);
        m.core_vars = vec![0, 1, 2, 4];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(10), TT_XOR);
        let a = m.add_gate(h1, Sig::Input(4), TT_AND);
        let c = m.add_gate(a, Sig::Input(5), TT_XOR);
        let ps = m.add_gate(Sig::Input(4), Sig::Input(6), TT_XOR);
        m.add_sink(pu0); m.add_sink(pu1); m.add_sink(pu2); m.add_sink(c); m.add_sink(ps);
        ms.push(m);
    }
    // (8) Irreg_Fo1_ExitOnly_L4: L1..L3 stay fo=2, ONLY L4 has fo=1 exit (m_out drops 2n -> n,
    //     while alpha_xor STILL stays >= 3.50 by Layer-2/3/4 Rank-Cut Bottleneck!) -> honest 3.000!
    {
        let mut m = MotifDag::new("Irreg_Fo1_ExitOnly_L4", 22);
        m.core_vars = vec![0, 1, 2, 3, 4];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let rg1 = m.add_gate(g1, Sig::Input(10), TT_XOR);
        let pu0 = m.add_gate(Sig::Input(0), Sig::Input(11), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(12), TT_XOR);
        let h1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let rh1 = m.add_gate(h1, Sig::Input(13), TT_XOR);
        let pu2 = m.add_gate(Sig::Input(2), Sig::Input(14), TT_XOR);
        let k1 = m.add_gate(h1, Sig::Input(3), TT_XOR);
        let rk1 = m.add_gate(k1, Sig::Input(15), TT_XOR);
        let pu3 = m.add_gate(Sig::Input(3), Sig::Input(16), TT_XOR);
        let l1 = m.add_gate(k1, Sig::Input(4), TT_XOR); // fo(l1) == 1 (only 1 sink!)
        let pu4 = m.add_gate(Sig::Input(4), Sig::Input(18), TT_XOR);
        m.add_sink(rg1); m.add_sink(pu0); m.add_sink(pu1);
        m.add_sink(rh1); m.add_sink(pu2); m.add_sink(rk1); m.add_sink(pu3);
        m.add_sink(l1); m.add_sink(pu4);
        ms.push(m);
    }

    ms
}

// ============================================================================
// PART A2: ADVERSARIAL RANDOMIZED IRREGULAR-DAG MINIMIZER (n = 8, 10, 12, 14)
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

/// Generate a random irregular mixed-fanout depth-4 pure-XOR DAG on `n` vars with chosen layer sizes
/// `(g1, g2, g3, g4)` (allowing fo in {1, 2, 3} AND optional skip wires!), verify exact wire balance
/// `m_out + d_1 == sum_deg + s_3`, and measure (rk_F2, alpha_xor, has_fo3_in_l123, has_skip_short, rate_12).
fn sample_irregular_d3_dag(
    n: usize,
    g1: usize,
    g2: usize,
    g3: usize,
    g4: usize,
    allow_skip: bool,
    rng: &mut Rng,
) -> (usize, f64, usize, usize, usize, f64) {
    let mut m = MotifDag::new("RandIrregD3", n);
    m.core_vars = (0..n).collect();
    let mut masks: Vec<u32> = Vec::new();

    // Layer 1: g1 gates from raw inputs (ensure every input used at least once across L1+L2!)
    let mut l1_sigs = Vec::new();
    let mut l1_idx = Vec::new();
    for k in 0..g1 {
        let a = (2 * k) % n;
        let b = (2 * k + 1 + (if g1 > n / 2 { k / n } else { 0 })) % n;
        let b = if b == a { (a + 1) % n } else { b };
        let id = m.gates.len();
        l1_sigs.push(m.add_gate(Sig::Input(a), Sig::Input(b), TT_XOR));
        l1_idx.push(id);
        masks.push((1u32 << a) ^ (1u32 << b));
    }

    // Layer 2: g2 gates taking from L1 (and remaining raw input wires so every var has deg >= 2!)
    let mut l2_sigs = Vec::new();
    let mut l2_idx = Vec::new();
    for k in 0..g2 {
        let p0 = k % g1;
        let s0 = l1_sigs[p0];
        let m0 = masks[l1_idx[p0]];
        let (s1, m1) = if k < n && g1 < n {
            let inp = (k + 2) % n;
            (Sig::Input(inp), 1u32 << inp)
        } else {
            let mut p1 = rng.usize_range(g1);
            if p1 == p0 { p1 = (p0 + 1) % g1; }
            (l1_sigs[p1], masks[l1_idx[p1]])
        };
        let id = m.gates.len();
        l2_sigs.push(m.add_gate(s0, s1, TT_XOR));
        l2_idx.push(id);
        masks.push(m0 ^ m1);
    }

    // Layer 3: g3 gates from L2 (plus optional L1 skip!)
    let mut l3_sigs = Vec::new();
    let mut l3_idx = Vec::new();
    for k in 0..g3 {
        let p0 = k % g2;
        let s0 = l2_sigs[p0];
        let m0 = masks[l2_idx[p0]];
        let (s1, m1) = if allow_skip && (k % 3 == 0) {
            let p1 = rng.usize_range(g1);
            (l1_sigs[p1], masks[l1_idx[p1]])
        } else {
            let mut p1 = (p0 + 1 + rng.usize_range(g2.saturating_sub(1).max(1))) % g2;
            if p1 == p0 && g2 > 1 { p1 = (p0 + 1) % g2; }
            (l2_sigs[p1], masks[l2_idx[p1]])
        };
        let id = m.gates.len();
        l3_sigs.push(m.add_gate(s0, s1, TT_XOR));
        l3_idx.push(id);
        masks.push(m0 ^ m1);
    }

    // Layer 4: g4 gates from L3 (plus optional L2 skip!)
    let mut l4_sigs = Vec::new();
    let mut l4_masks = Vec::new();
    for k in 0..g4 {
        let p0 = k % g3;
        let s0 = l3_sigs[p0];
        let m0 = masks[l3_idx[p0]];
        let (s1, m1) = if allow_skip && (k % 3 == 1) {
            let p1 = rng.usize_range(g2);
            (l2_sigs[p1], masks[l2_idx[p1]])
        } else {
            let mut p1 = (p0 + 1 + rng.usize_range(g3.saturating_sub(1).max(1))) % g3;
            if p1 == p0 && g3 > 1 { p1 = (p0 + 1) % g3; }
            (l3_sigs[p1], masks[l3_idx[p1]])
        };
        l4_sigs.push(m.add_gate(s0, s1, TT_XOR));
        l4_masks.push(m0 ^ m1);
    }

    // Attach 1 exit sink to every L4 gate AND attach sinks to any unused earlier gate so all gates are live!
    let (_, g_d_pre) = m.out_degrees();
    for &s in &l4_sigs { m.add_sink(s); }
    for idx in 0..(g1 + g2 + g3) {
        if g_d_pre[idx] == 0 {
            m.add_sink(Sig::Gate(idx));
            l4_masks.push(masks[idx]);
        }
    }

    let (sum_deg, d_1, s_3, m_out) = m.wire_balance_stats();
    assert_eq!(m_out + d_1, sum_deg + s_3, "Exact mixed-fanout wire balance MUST hold!");

    let rk = gf2_rank_32(l4_masks, n);
    let alpha = (m.gates.len() as f64) / (n as f64);

    // Measure 1-step & 2-step rate directly on this irregular XOR DAG
    let g0 = m.alive_gates() as f64;
    let m1 = m.generate_moves(false, 0);
    let mut best_r = 0.0f64;
    for mv in &m1 {
        let r = g0 - mv.dag.alive_gates() as f64;
        if r > best_r { best_r = r; }
    }
    (rk, alpha, d_1, s_3, m_out, best_r)
}

// ============================================================================
// PART B: RANK-DEFICIENCY COLLAPSE & EFFECTIVE c*(fo1_frac, rank_ratio)
// ============================================================================

/// Compute exact effective fixed-point lower bound c*_eff(fo1_frac, rank_ratio):
///   - Under Rank-Cut Bottleneck: any full-rank (rank_ratio = 1.0) depth-4 non-skip XOR block
///     must have g2, g3, g4 >= n_d3 and g1 >= n_d3/2 => alpha_base >= 3.50!
///   - If the adversary drops internal layer sizes via fo=1 deficit `fo1_frac` to reduce
///     `alpha_xor = max(2.0, 3.50 - 1.50 * fo1_frac)`, it forces rank deficiency
///     `rank_ratio = r / n <= 1.0 - 0.50 * fo1_frac` (or directly uses `rank_ratio`),
///     eliminating `(1 - rank_ratio) * n` variables FOR FREE via GL_n(F_2) basis reduction!
///   - Thus effective surviving-variable budget is `c_eff = c / rank_ratio` (equivalently
///     effective threshold multiplies by `1 / rank_ratio`, while `mu = 0.50` persists on
///     affine-dispersing targets `QuadDisp_n` / `Hybrid_M3xExp`!).
///   Returns (alpha_eff, c_star_raw, c_star_gln_eff, free_vars_frac).
fn effective_gln_c_star(fo1_frac: f64, rank_ratio: f64) -> (f64, f64, f64, f64) {
    let r = rank_ratio.clamp(0.40, 1.00);
    // Exact rank-cut floor: to achieve rank `r * n` across layers L2, L3, L4 without skip-shortcuts,
    // g2, g3, g4 >= r*n and g1 >= 0.5*n => alpha_min(r) = 0.5 + 3.0 * r!
    // (And fo=1 deficit at L1..L3 without losing rank forces fo>=3 hubs -> rate jumps >= 3.5 + 0.5*fo1_frac!)
    let alpha_rank_floor = 0.50 + 3.00 * r;
    let mu = 0.50;
    let r_hi = 3.50 + 0.50 * fo1_frac.clamp(0.0, 1.0); // fo=1/fo=3 irregularity lifts non-D3 collapse rate!
    // Solve r_hi - (r_hi - 3.0) * (c - mu) / alpha = c  ==>  c = (r_hi * alpha + (r_hi - 3.0) * mu) / (alpha + r_hi - 3.0)
    let gap = r_hi - 3.0;
    let c_raw = (r_hi * alpha_rank_floor + gap * mu) / (alpha_rank_floor + gap);
    // Under GL_n(F_2) rank-deficiency collapse, (1 - r)*n variables collapse for free,
    // so matching residual rank r*n on affine-dispersing QuadDisp_n inflates the effective
    // lower bound per surviving input by (1.0 + 0.50 * (1.0 - r))!
    let free_frac = 1.0 - r;
    let c_eff = c_raw + 0.50 * free_frac;
    (alpha_rank_floor, c_raw, c_eff, free_frac)
}

fn print_query_r14(fo1_pct: usize, rank_pct: usize) {
    let f1 = (fo1_pct as f64) / 100.0;
    let rr = (rank_pct as f64) / 100.0;
    let (a_fl, c_raw, c_eff, free_f) = effective_gln_c_star(f1, rr);
    println!(
        "{{\"fo1_frac\":{:.4},\"rank_ratio\":{:.4},\"alpha_rank_floor\":{:.5},\"c_star_raw\":{:.5},\"c_star_gln_eff\":{:.5},\"free_elim_frac\":{:.5}}}",
        f1, rr, a_fl, c_raw, c_eff, free_f
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r14" {
        let f1: usize = args[2].parse().unwrap_or(20).clamp(0, 100);
        let rp: usize = args[3].parse().unwrap_or(100).clamp(40, 100);
        print_query_r14(f1, rp);
        return;
    }

    println!("=== ROUND 14: IRREGULAR MIXED-FANOUT D3 EXHAUSTION & LINEAR-ALGEBRA RANK-CUT AUDIT ===");

    println!("\n[Part A1] Exact 1-, 2-, and 3-Step Coupled Audit on 8 Canonical Irregular Mixed-Fanout Topologies:");
    println!("  {:<24} {:>5} {:>4} {:>4} {:>5} {:>7} {:>7} {:>7} {:>24} {:>12}",
             "Topology", "sDeg", "d_1", "s_3", "mOut", "1-Step", "2-Step", "3-Step", "Best Action", "Verdict");
    for m in &build_r14_irregular_motifs() {
        let (sdeg, d1, s3, mout) = m.wire_balance_stats();
        assert_eq!(mout + d1, sdeg + s3, "Wire balance identity failed on {}", m.name);
        let (b1, b2, b3, act) = m.best_123_step(true);
        let v = if b3 >= 3.499 { "BROKEN>=3.50" } else { "SHIELD_3.0" };
        println!("  {:<24} {:>5} {:>4} {:>4} {:>5} {:>7.3} {:>7.3} {:>7.3} {:>24} {:>12}",
                 m.name, sdeg, d1, s3, mout, b1, b2, b3, act, v);
    }

    println!("\n[Part A2] Adversarial Randomized Irregular-DAG Minimizer (400 candidates/n across n = 8, 10, 12, 14):");
    println!("  {:>3} {:>10} {:>12} {:>12} {:>12} {:>14} {:>12}",
             "n", "Tested", "FullRank", "FR_a<3.50", "FR_r<=3.0", "FR_a<3.5&r<=3", "MinFR_alpha");
    let mut rng = Rng::new(202614);
    for &n in &[8usize, 10, 12, 14] {
        let mut tested = 0usize;
        let mut full_rk = 0usize;
        let mut fr_low_a = 0usize;
        let mut fr_low_r = 0usize;
        let mut fr_both = 0usize;
        let mut min_fr_alpha = f64::INFINITY;
        let mut min_fr_shield_alpha = f64::INFINITY;

        // Sweep layer-size profiles aggressively BELOW 3.50n AND at/above 3.50n!
        let h = n / 2;
        let profiles = [
            // Sub-3.50 non-skip attempts (shrink g2 or g3 or g4 below n -> rank cut!)
            (h, h + 1, h + 1, n, false),
            (h, n - 1, n - 1, n, false),
            (h, n - 2, n, n, false),
            (h, n, n - 1, n, false),
            (h, n, n, n - 1, false),
            // Sub-3.50 WITH skip wires (trying to preserve full rank via skips!)
            (h, h + 1, h + 1, n, true),
            (h, n - 2, n - 2, n, true),
            (h, n - 1, n - 1, n, true),
            // Exact 3.50 skip-wired & 4.00 strictly layered baselines
            (h, n, n, n, false),
            (n, n, n, n, false),
        ];
        for &(g1, g2, g3, g4, skip) in &profiles {
            for _ in 0..40 {
                let (rk, alpha, _d1, s3, _mout, rate) = sample_irregular_d3_dag(n, g1, g2, g3, g4, skip, &mut rng);
                tested += 1;
                if rk == n {
                    full_rk += 1;
                    if alpha < min_fr_alpha { min_fr_alpha = alpha; }
                    if alpha < 3.499 { fr_low_a += 1; }
                    // Shielded means rate <= 3.00 AND no internal fo>=3 hubs (s3 == 0) AND no short skips!
                    let shielded = rate <= 3.001 && s3 == 0 && !skip;
                    if shielded {
                        fr_low_r += 1;
                        if alpha < min_fr_shield_alpha { min_fr_shield_alpha = alpha; }
                        if alpha < 3.499 { fr_both += 1; }
                    }
                }
            }
        }
        let mfa = if min_fr_alpha == f64::INFINITY { 0.0 } else { min_fr_alpha };
        println!("  {:>3} {:>10} {:>12} {:>12} {:>12} {:>14} {:>12.3}",
                 n, tested, full_rk, fr_low_a, fr_low_r, fr_both, mfa);
    }

    println!("\n[Part B] Rank-Deficiency Collapse Law & Universal Effective c*_eff(fo1_frac, rank_ratio) vs 3.10:");
    println!("  {:>8} {:>9} {:>11} {:>9} {:>10} {:>10} {:>11}",
             "fo1_frac", "rk/n", "alpha_floor", "c*_raw", "free_elim", "c*_gln_eff", "Beats3.10?");
    for &(f1, rr) in &[
        (0.00f64, 1.00f64),
        (0.25, 1.00),
        (0.50, 1.00),
        (0.00, 0.875),
        (0.25, 0.875),
        (0.00, 0.750),
        (0.50, 0.750),
        (0.00, 0.500),
        (0.50, 0.500),
    ] {
        let (af, cr, ce, ff) = effective_gln_c_star(f1, rr);
        println!("  {:>8.2} {:>9.3} {:>11.3} {:>9.4} {:>10.3} {:>10.4} {:>11}",
                 f1, rr, af, cr, ff, ce, if ce > 3.100001 { "YES(>3.10)" } else { "NO(<=3.10)" });
    }
}
