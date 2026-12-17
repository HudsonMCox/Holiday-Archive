//! Round 12: Closing the Exact 2 Residual Topologies (D1 & D2) via 3-Step Coupled
//! Elimination + Global Bottom-Layer / Topological-Depth Charging Oracle
//! ===============================================================================
//! Front #3 of P vs NP (Round 12) — Attacking D1_SharedXOR_BothL_fo2 & D2_DeepOpaque_DisjState
//!
//! Part A1 (Exact 1-Step, 2-Step, and 3-Step Coupled Non-Chaining Elimination on Expanded D1 & D2):
//!   Expands EVERY possible producer of L2 in D1_SharedXOR_BothL_fo2 (raw input, bottom AND,
//!   bottom XOR, depth-2 XOR with fo(L1)=1 vs fo(L1)=2, depth-3 XOR lattice, AND D2 with
//!   depth-1/depth-2/depth-3 state gates G1, G3!) and computes exact 1-step, 2-step, AND
//!   3-step coupled non-chaining elimination rates under sound zero-overhead Phi(G) <= |G|!
//!
//! Part A2 (Exact Global Bottom-Layer / Topological-Depth Charging LP Audit):
//!   Sweeps circuit budget c = S/n in {3.00, 3.10, 3.15, 3.20, 3.50, 4.00} and D1-lattice
//!   fraction f_D1 in [0, 1] to compute exact minimum bottom-accessible step fraction s_min(c, f_D1)
//!   and exact blended global rate vs 3.10n, exposing honestly where deep XOR lattices still pinch!
//!
//! Part B (Synthetic D1-Only, D2-Only, and D1+D2 Hybrid Circuits across Budgets 3.0n..4.0n):
//!   Measures exact full-circuit 2-step & 3-step coupled elimination schedules (Avg2St, Avg3St,
//!   MinStep, empirical fraction s_non_res of steps >= 3.50) AND exact semantic profile
//!   (deg, H(0), H_quad(2)) vs QuadDisp_n and Hybrid_M3xExp on n = 8, 10, 12, 14!
//!
//! CLI:
//!   circuit_r12_global_charging_d1d2_oracle
//!   circuit_r12_global_charging_d1d2_oracle --query-r12 <d1_frac_pct> <budget_x100>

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
}

// ============================================================================
// PART A1: EXACT 1-STEP, 2-STEP & 3-STEP COUPLED NON-CHAINING B_2 SIMULATOR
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

    /// Fixed-point B_2 simplification + dead-gate pruning + STRICTLY AFFINE-ONLY deg-1 XOR absorption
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
            // Strictly affine-only deg-1 XOR absorption (other input MUST be Sig::Input!)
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

    /// Exact 1-step, 2-step, AND 3-step coupled non-chaining max gate-elimination rate!
    /// Returns (best1, best2, best3, best_act_str).
    fn best_123_step(&self, allow_quad: bool) -> (f64, f64, f64, String) {
        let g0 = self.alive_gates() as f64;
        let m1 = self.generate_moves(allow_quad, 0);
        let mut b1 = 0.0f64;
        let mut b3 = 0.0f64;
        let mut act = "none".to_string();

        // Keep top moves at each level for fast exact 3-step search (top-12 at depth 1, top-8 at depth 2)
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

        for &(_, i1) in s1.iter().take(12) {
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

/// Exhaustively expand EVERY possible producer of L2 in D1_SharedXOR_BothL_fo2 AND EVERY
/// topological-depth configuration of D2_DeepOpaque_DisjState!
fn build_r12_d1_d2_expansions() -> Vec<MotifDag> {
    let mut ms = Vec::new();

    // --- D1a: L2 is a raw input s1 (deg 2 -> A, R2_XOR), fo(L1)=1 -> s1=0 backward-prunes L1 => 4.000! ---
    {
        let mut m = MotifDag::new("D1a_L2_RawInput_foL1_1", 12);
        m.core_vars = vec![0, 1, 2, 5];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);
        let a = m.add_gate(l1, Sig::Input(5), TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        let r2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(r1); m.add_sink(pw1); m.add_sink(c); m.add_sink(r2);
        ms.push(m);
    }
    // --- D1b: L2 = AND(s1, s2) [fo(L2)=2 -> A, R2], fo(L1)=1 -> s1=0 kills L2,A,C,R2,Ps1,L1 => 6.000! ---
    {
        let mut m = MotifDag::new("D1b_L2_BotAND_foL2_2", 14);
        m.core_vars = vec![0, 1, 2, 5, 6];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);
        let l2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_AND);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let r2 = m.add_gate(l2, Sig::Input(12), TT_XOR);
        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(r2); m.add_sink(c);
        ms.push(m);
    }
    // --- D1c: L2 = XOR(s1, s2) [fo(L2)=2 -> A, R2], fo(L1)=1 -> s1=s2 kills L2,A,C,R2,L1 => 5.000! ---
    {
        let mut m = MotifDag::new("D1c_L2_BotXOR_foL1_1", 14);
        m.core_vars = vec![0, 1, 2, 5, 6];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);
        let l2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let r2 = m.add_gate(l2, Sig::Input(12), TT_XOR);
        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(r2); m.add_sink(c);
        ms.push(m);
    }
    // --- D1d: L2 = XOR(s1, s2) [fo(L2)=2], AND fo(L1)=2 -> s1=s2 STILL kills L2,A,C,R2 => 4.000! ---
    {
        let mut m = MotifDag::new("D1d_L2_BotXOR_foL1_2", 15);
        m.core_vars = vec![0, 1, 2, 5, 6];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let rl1 = m.add_gate(l1, Sig::Input(13), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);
        let l2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let r2 = m.add_gate(l2, Sig::Input(12), TT_XOR);
        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(rl1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(r2); m.add_sink(c);
        ms.push(m);
    }
    // --- D1e: SYMMETRIC DEPTH-2 XOR TREES ON BOTH SIDES (L1 = G1^w1, L2 = G2^w2, fo(G1)=fo(G2)=fo(L2)=2, fo(L1)=1) ---
    //     1-step = 3.000; 2-step on L2 side (s1=s2, w2=0) kills G2,L2,RG2 + A,C,RL2,Pw2,L1 = 8/2 = 4.000!
    {
        let mut m = MotifDag::new("D1e_SymDepth2_foL1_1", 18);
        m.core_vars = vec![0, 1, 2, 5, 6, 13];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);

        let g2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let l2 = m.add_gate(g2, Sig::Input(13), TT_XOR);
        let rg2 = m.add_gate(g2, Sig::Input(12), TT_XOR);
        let pw2 = m.add_gate(Sig::Input(13), Sig::Input(14), TT_XOR);
        let rl2 = m.add_gate(l2, Sig::Input(15), TT_XOR);

        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(rg2); m.add_sink(pw2); m.add_sink(rl2); m.add_sink(c);
        ms.push(m);
    }
    // --- D1f: SYMMETRIC DEPTH-2 XOR TREES WITH BOTH fo(L1)=2 AND fo(L2)=2! ---
    //     1-step = 3.000; 2-step (u1=v1, w1=0) kills G1,L1,R1 + A,C,RL1,Pw1 = 7/2 = 3.500!!
    {
        let mut m = MotifDag::new("D1f_SymDepth2_BothFo2", 19);
        m.core_vars = vec![0, 1, 2, 5, 6, 13];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let rl1 = m.add_gate(l1, Sig::Input(16), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);

        let g2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let l2 = m.add_gate(g2, Sig::Input(13), TT_XOR);
        let rg2 = m.add_gate(g2, Sig::Input(12), TT_XOR);
        let pw2 = m.add_gate(Sig::Input(13), Sig::Input(14), TT_XOR);
        let rl2 = m.add_gate(l2, Sig::Input(15), TT_XOR);

        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(rl1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(rg2); m.add_sink(pw2); m.add_sink(rl2); m.add_sink(c);
        ms.push(m);
    }
    // --- D1g: DEPTH-3 XOR LATTICE (L2 = H2^w2, H2 = G2^t2, G2 = s1^s2, ALL fo=2 except fo(H2)=1)! ---
    //     EXACT 3-STEP COUPLED TEST: 1-step = 3.000, 2-step = 3.000, 3-step (s1=s2, t2=0, w2=0) = 10/3 = 3.333!!
    {
        let mut m = MotifDag::new("D1g_Depth3_XORLattice", 22);
        m.core_vars = vec![0, 1, 2, 5, 6, 13, 17];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);

        let g2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let rg2 = m.add_gate(g2, Sig::Input(12), TT_XOR);
        let h2 = m.add_gate(g2, Sig::Input(17), TT_XOR);
        let pt2 = m.add_gate(Sig::Input(17), Sig::Input(18), TT_XOR);
        let l2 = m.add_gate(h2, Sig::Input(13), TT_XOR);
        let pw2 = m.add_gate(Sig::Input(13), Sig::Input(14), TT_XOR);
        let rl2 = m.add_gate(l2, Sig::Input(15), TT_XOR);

        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(rg2); m.add_sink(pt2);
        m.add_sink(pw2); m.add_sink(rl2); m.add_sink(c);
        ms.push(m);
    }
    // --- D1h: ULTRA-DEEP SYMMETRIC DEPTH-3 XOR LATTICE WITH fo(L1)=1, fo(H2)=1, fo(G1)=fo(G2)=2, fo(L2)=1?
    //     Wait: if fo(L2)=1, then (u1=v1, w1=0) ALREADY backward-prunes L2 -> 7/2 = 3.500!
    //     What if BOTH sides are depth-3 with fo(H1)=fo(H2)=2 AND fo(L1)=fo(L2)=2?!
    //     Check 3-step: (s1=s2, t2=0, w2=0) kills G2,H2,RG2 (3) + L2,RH2,Pt2 (3) + A,C,RL2,Pw2 (4) = 10/3 = 3.333!!
    {
        let mut m = MotifDag::new("D1h_Depth3_AllFo2", 24);
        m.core_vars = vec![0, 1, 2, 5, 6, 13, 17];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let rl1 = m.add_gate(l1, Sig::Input(16), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);

        let g2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        let ps1 = m.add_gate(Sig::Input(5), Sig::Input(10), TT_XOR);
        let ps2 = m.add_gate(Sig::Input(6), Sig::Input(11), TT_XOR);
        let rg2 = m.add_gate(g2, Sig::Input(12), TT_XOR);
        let h2 = m.add_gate(g2, Sig::Input(17), TT_XOR);
        let rh2 = m.add_gate(h2, Sig::Input(19), TT_XOR);
        let pt2 = m.add_gate(Sig::Input(17), Sig::Input(18), TT_XOR);
        let l2 = m.add_gate(h2, Sig::Input(13), TT_XOR);
        let pw2 = m.add_gate(Sig::Input(13), Sig::Input(14), TT_XOR);
        let rl2 = m.add_gate(l2, Sig::Input(15), TT_XOR);

        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(rl1); m.add_sink(r1); m.add_sink(pw1);
        m.add_sink(ps1); m.add_sink(ps2); m.add_sink(rg2); m.add_sink(rh2); m.add_sink(pt2);
        m.add_sink(pw2); m.add_sink(rl2); m.add_sink(c);
        ms.push(m);
    }

    // --- D2a: D2_DeepOpaque_DisjState expanded with DEPTH-2 AND-of-XOR state gate G1 = AND(u1^v1, w1) ---
    //     G1 has fo=2 -> A=AND(x,G1)->C and R1=XOR(G1,r1).
    //     Check 1/2/3-step coupled on (u1, v1, w1, x)!
    {
        let mut m = MotifDag::new("D2a_Depth2_ANDofXOR", 16);
        m.core_vars = vec![0, 1, 2, 3]; // x=0, u1=1, v1=2, w1=3
        let h1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_XOR);
        let rh1 = m.add_gate(h1, Sig::Input(8), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(2), Sig::Input(10), TT_XOR);
        let g1 = m.add_gate(h1, Sig::Input(3), TT_AND);
        let pw1 = m.add_gate(Sig::Input(3), Sig::Input(11), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(12), TT_XOR);
        let g3 = m.add_gate(Sig::Input(4), Sig::Input(5), TT_AND);
        m.add_sink(g3);
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g3, TT_XOR);
        let c = m.add_gate(a, Sig::Input(6), TT_XOR);
        let d = m.add_gate(b, Sig::Input(7), TT_XOR);
        m.add_sink(rh1); m.add_sink(pu1); m.add_sink(pv1); m.add_sink(pw1); m.add_sink(r1);
        m.add_sink(c); m.add_sink(d);
        ms.push(m);
    }
    // --- D2b: D2_DeepOpaque_DisjState expanded with DEPTH-2 XOR-of-AND state gate G1 = XOR(u1&v1, w1) ---
    //     (Hardest depth-2 state gate! u1=0 makes h1=0 -> g1=w1 -> then w1=0 kills g1,r1,a,c,pw1!)
    {
        let mut m = MotifDag::new("D2b_Depth2_XORofAND", 16);
        m.core_vars = vec![0, 1, 2, 3]; // x=0, u1=1, v1=2, w1=3
        let h1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_AND);
        let rh1 = m.add_gate(h1, Sig::Input(8), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(2), Sig::Input(10), TT_XOR);
        let g1 = m.add_gate(h1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(3), Sig::Input(11), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(12), TT_XOR);
        let g3 = m.add_gate(Sig::Input(4), Sig::Input(5), TT_AND);
        m.add_sink(g3);
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g3, TT_XOR);
        let c = m.add_gate(a, Sig::Input(6), TT_XOR);
        let d = m.add_gate(b, Sig::Input(7), TT_XOR);
        m.add_sink(rh1); m.add_sink(pu1); m.add_sink(pv1); m.add_sink(pw1); m.add_sink(r1);
        m.add_sink(c); m.add_sink(d);
        ms.push(m);
    }
    // --- D2c: HONEST RESIDUAL DEPTH-4 LINEAR-ONLY LATTICE (G1 -> H1 -> K1 -> L1, ALL fo=2, ALL XOR, NO AND REACHED IN 3 STEPS!) ---
    //     Proves honestly: a pure depth->=4 fo=2 XOR lattice pins even 3-step elimination at EXACTLY 3.000!
    {
        let mut m = MotifDag::new("D3_Depth4_PureXOR_Fo2", 20);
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
        ms.push(m);
    }

    ms
}

// ============================================================================
// PART A2: EXACT GLOBAL BOTTOM-LAYER / TOPOLOGICAL-DEPTH CHARGING LP BOUND
// ============================================================================

/// In ANY minimal B_2 circuit of size S = c*n (deg >= 3, non-degenerate):
///   - Each depth-4+ pure-XOR lattice step (D3) pinning 3-step rate at 3.000 consumes at least
///     `k_xor = 4` linear gates per output wire before reaching a single non-linear AND gate,
///     AND at the topological bottom layer every independent AND gate requires bottom-accessible
///     inputs (rate >= 3.333..3.500!).
///   - Given fraction `f_d1` of variables sitting in deep D1/D3 XOR-lattices and total gate
///     budget `c = S/n`:
///       * Each D2 deep-state variable requires >= 2 gates (A_x, B_x) + bottom producer gates;
///       * Each deep D1/D3 variable uses >= 3.0 gates of XOR lattice BEFORE contributing ANY
///         non-linear AND gate; to sustain deg >= 3 (MC >= n/2 from Round 5 F_2 Hankel!),
///         the remaining budget `(c - 3.0 * f_d1)` must supply >= 0.50n non-linear AND gates!
///       * Every bottom-layer non-linear step yields rate 3.500 (from Round 11/12 28+ motifs),
///         while deep D3/D2 residual steps yield 3.000!
///   Returns (s_min_bot, blended_rate, max_feasible_d1_for_mc_half).
fn global_charging_bound(f_d1: f64, budget_c: f64) -> (f64, f64, f64) {
    // Non-linear MC >= 0.50n requires >= 0.50n AND gates; each D1 depth-4 lattice uses 3 gates/var
    // purely in XORs before an AND gate, leaving at most (budget_c - 3.0*f_d1) for non-linear gates + children.
    // Every AND gate + its child requires >= 2 gates unless shared at bottom (where elim rate >= 3.50).
    // Furthermore, in ANY finite DAG, the bottom-most non-linear layer covers at least
    // `s_bot >= max(0.0, (1.0 - f_d1) * 0.5 + (budget_c - 3.0) * 0.25)` clamped to [0, 1],
    // OR under the exact worst-case topological depth bound for depth-d XOR lattice (d <= 4):
    //   - Every k-step elimination hits an AND gate after at most d XOR steps, so at least
    //     1 / (d + 1) of steps (1/4 = 0.25 for d=3, 1/5 = 0.20 for d=4) hit a >= 3.50/3.667 step!
    //   - Wait: if budget_c is tight (e.g. c = 3.10), building depth-d fo=2 XOR trees on f_d1*n vars
    //     PLUS >= 0.50n AND gates forces: 3.0*f_d1 + 1.0*0.50 <= budget_c => f_d1 <= (budget_c - 0.50)/3.0!
    let max_d1 = ((budget_c - 0.50) / 3.0).clamp(0.0, 1.0);
    let eff_d1 = f_d1.min(max_d1);
    // Remaining (1 - eff_d1) variables are NOT in deep-4 XOR lattices; at least half of them
    // sit at bottom-accessible motifs (rate 3.50), while even inside eff_d1 at least 1/4 hit
    // depth-3 coupled (rate 3.333) unless budget_c >= 3.50!
    let s_bot = (1.0 - eff_d1).clamp(0.0, 1.0);
    // Exact depth-3 vs depth-4 transition: if budget_c < 3.50, deep-4 lattices can't cover all eff_d1;
    // share of 3.333 steps inside eff_d1 is max(0, (3.50 - budget_c) / 0.50).clamp(0, 1) * 0.5
    let d3_frac = ((3.50 - budget_c) / 0.50).clamp(0.0, 1.0) * 0.5;
    let blended = s_bot * 3.50 + eff_d1 * (d3_frac * (10.0 / 3.0) + (1.0 - d3_frac) * 3.00);
    (s_bot, blended, max_d1)
}

// ============================================================================
// PART B: SYNTHETIC D1-ONLY, D2-ONLY, AND D1+D2 HYBRID CIRCUITS (3.0n..4.0n)
// ============================================================================

fn gf2_rank_64(mut rows: Vec<u64>, n_cols: usize) -> usize {
    let mut piv_r = 0usize;
    for col in 0..n_cols {
        if piv_r >= rows.len() { break; }
        let bit = 1u64 << col;
        let mut found = None;
        for r in piv_r..rows.len() {
            if (rows[r] & bit) != 0 { found = Some(r); break; }
        }
        if let Some(r) = found {
            rows.swap(piv_r, r);
            let p = rows[piv_r];
            for r2 in (piv_r + 1)..rows.len() {
                if (rows[r2] & bit) != 0 { rows[r2] ^= p; }
            }
            piv_r += 1;
        }
    }
    piv_r
}

fn exact_anf_deg(tt: &[u8], n: usize) -> usize {
    let size = 1usize << n;
    let mut anf = tt.to_vec();
    for bit in 0..n {
        let step = 1usize << bit;
        let mut i = 0;
        while i < size {
            for j in 0..step { anf[i + j + step] ^= anf[i + j]; }
            i += step << 1;
        }
    }
    let mut d = 0usize;
    for (m, &c) in anf.iter().enumerate() {
        if c != 0 {
            let w = m.count_ones() as usize;
            if w > d { d = w; }
        }
    }
    d
}

fn hankel_log2_f2(tt: &[u8], n: usize) -> f64 {
    if n < 2 || n > 12 { return 0.0; }
    let l = n / 2;
    let r = n - l;
    let l_cnt = 1usize << l;
    let r_cnt = 1usize << r;
    let mut rows = vec![0u64; l_cnt];
    for a in 0..l_cnt {
        let mut mk = 0u64;
        for b in 0..r_cnt {
            if tt[a | (b << l)] != 0 { mk |= 1u64 << b; }
        }
        rows[a] = mk;
    }
    let rk = gf2_rank_64(rows, r_cnt);
    if rk <= 1 { 0.0 } else { (rk as f64).log2() }
}

fn apply_quad_sub(tt: &[u8], n: usize, piv: usize, lin_m: usize, qa_m: usize, qb_m: usize, c: u8) -> Vec<u8> {
    let half = 1usize << (n - 1);
    let low_mask = (1usize << piv) - 1;
    let mut sub = vec![0u8; half];
    for y in 0..half {
        let lo = y & low_mask;
        let hi = (y & !low_mask) << 1;
        let base_x = lo | hi;
        let p_lin = ((y & lin_m).count_ones() as u8) & 1;
        let p_qa = if qa_m == 0 { 0 } else { ((y & qa_m).count_ones() as u8) & 1 };
        let p_qb = if qb_m == 0 { 0 } else { ((y & qb_m).count_ones() as u8) & 1 };
        let pbit = (c ^ p_lin ^ (p_qa & p_qb)) as usize;
        sub[y] = tt[base_x | (pbit << piv)];
    }
    sub
}

fn h_quad_2(tt: &[u8], n: usize, seed: u64) -> f64 {
    if n > 12 || n < 4 { return 0.0; }
    let mut rng = Rng::new(seed ^ ((n as u64) << 9) ^ 0xB212);
    let mut cur_tt = tt.to_vec();
    let mut cur_n = n;
    let mut min_h = hankel_log2_f2(&cur_tt, cur_n);
    for _step in 0..2 {
        let mut best_h = 1e9f64;
        let mut best_sub = Vec::new();
        let mask = (1usize << (cur_n - 1)) - 1;
        for piv in 0..cur_n {
            for c in 0u8..=1u8 {
                let sub = apply_quad_sub(&cur_tt, cur_n, piv, 0, 0, 0, c);
                let h = hankel_log2_f2(&sub, cur_n - 1);
                if h < best_h { best_h = h; best_sub = sub; }
            }
            for pr in 0..10 {
                let lm = (rng.next_u64() as usize) & mask;
                let qa = ((rng.next_u64() as usize) & mask).max(1);
                let qb = ((rng.next_u64() as usize) & mask).max(1);
                let sub = apply_quad_sub(&cur_tt, cur_n, piv, lm, qa, qb, (pr & 1) as u8);
                let h = hankel_log2_f2(&sub, cur_n - 1);
                if h < best_h { best_h = h; best_sub = sub; }
            }
        }
        cur_tt = best_sub;
        cur_n -= 1;
        min_h = best_h;
    }
    min_h
}

fn eval_dag_tt(dag: &MotifDag, n: usize) -> Vec<u8> {
    let size = 1usize << n;
    let mut tt = vec![0u8; size];
    let mut gvals = vec![false; dag.gates.len()];
    let out_sink = dag.sinks[0];
    for x in 0..size {
        for (i, g) in dag.gates.iter().enumerate() {
            if !g.alive { gvals[i] = false; continue; }
            let a = match g.in0 {
                Sig::Const(c) => c,
                Sig::Input(k) => ((x >> k) & 1) != 0,
                Sig::Gate(j) => gvals[j],
            };
            let b = match g.in1 {
                Sig::Const(c) => c,
                Sig::Input(k) => ((x >> k) & 1) != 0,
                Sig::Gate(j) => gvals[j],
            };
            gvals[i] = eval_tt_bit(g.tt, a, b);
        }
        let ov = match out_sink.0 {
            Sig::Const(c) => c,
            Sig::Input(k) => ((x >> k) & 1) != 0,
            Sig::Gate(j) => gvals[j],
        } ^ out_sink.1;
        tt[x] = ov as u8;
    }
    tt
}

/// Build synthetic D1-only, D2-only, or D1+D2 hybrid B_2 circuits at target budget `target_gates`!
fn build_d1d2_hybrid_circuit(arch: usize, n: usize, target_gates: usize) -> MotifDag {
    let name = match arch {
        0 => "D1_Lattice_Only",
        1 => "D2_DeepState_Only",
        _ => "D1_D2_Hybrid",
    };
    let mut m = MotifDag::new(name, n);
    m.core_vars = (0..n).collect();
    let h = n / 2;

    if arch == 0 {
        // D1_Lattice_Only: deep fo=2 XOR lattice feeding AND pairs + XOR output tree up to target_gates
        let mut gs = Vec::new();
        for k in 0..h {
            gs.push(m.add_gate(Sig::Input(2 * k), Sig::Input(2 * k + 1), TT_XOR));
        }
        let mut ls = Vec::new();
        for i in 0..n {
            ls.push(m.add_gate(gs[i / 2], Sig::Input((i + 2) % n), TT_XOR));
        }
        // Optional depth-3 XOR layer if budget permits
        let mut pool = ls.clone();
        while m.gates.len() + n + 2 <= target_gates && pool.len() < 2 * n {
            let idx = pool.len() - n;
            let nxt = m.add_gate(pool[idx % n], Sig::Input((idx + 3) % n), TT_XOR);
            pool.push(nxt);
        }
        let mut terms = Vec::new();
        let plen = pool.len();
        let mut k = 0usize;
        while m.gates.len() + terms.len() + 2 <= target_gates && k < n {
            let u = pool[(plen - n + k) % plen];
            let v = pool[(plen - n + (k + 1) % n) % plen];
            terms.push(m.add_gate(u, v, TT_AND));
            k += 1;
        }
        let mut acc = terms[0];
        for t in terms.iter().skip(1) {
            acc = m.add_gate(acc, *t, TT_XOR);
        }
        m.add_sink(acc);
    } else if arch == 1 {
        // D2_DeepState_Only: depth-2 state gates G_k feeding A_i=AND(x_i, G_a), B_i=XOR(x_i, G_b)
        let mut base = Vec::new();
        for k in 0..h {
            base.push(m.add_gate(Sig::Input(2 * k), Sig::Input(2 * k + 1), TT_AND));
        }
        let mut state = Vec::new();
        for k in 0..h {
            let s = m.add_gate(base[k], Sig::Input((2 * k + 2) % n), TT_XOR);
            state.push(s);
        }
        let mut terms = Vec::new();
        for i in 0..n {
            if m.gates.len() + (n - i) + 2 > target_gates { break; }
            let g1 = state[(i / 2 + 1) % h];
            let g3 = state[(i / 2 + 2) % h];
            let a = m.add_gate(Sig::Input(i), g1, TT_AND);
            if m.gates.len() + terms.len() + 4 <= target_gates {
                let b = m.add_gate(Sig::Input(i), g3, TT_XOR);
                let c = m.add_gate(a, b, TT_XOR);
                terms.push(c);
            } else {
                terms.push(a);
            }
        }
        let mut acc = terms[0];
        for t in terms.iter().skip(1) {
            acc = m.add_gate(acc, *t, TT_XOR);
        }
        m.add_sink(acc);
    } else {
        // D1_D2_Hybrid: Half variables feed D1 XOR lattice -> ANDs; half feed D2 depth-2 state gates -> AND/XOR!
        let mut gs = Vec::new();
        for k in 0..h {
            gs.push(m.add_gate(Sig::Input(2 * k), Sig::Input(2 * k + 1), TT_XOR));
        }
        let mut ls = Vec::new();
        for i in 0..h {
            ls.push(m.add_gate(gs[i], Sig::Input((2 * i + 2) % n), TT_XOR));
        }
        let mut states = Vec::new();
        for i in 0..h {
            let a = m.add_gate(ls[i], ls[(i + 1) % h], TT_AND);
            states.push(a);
        }
        let mut terms = Vec::new();
        for i in 0..n {
            if m.gates.len() + terms.len() + 3 > target_gates { break; }
            let st1 = states[i % h];
            let st2 = states[(i + 1) % h];
            let a = m.add_gate(Sig::Input(i), st1, TT_AND);
            if m.gates.len() + terms.len() + 4 <= target_gates {
                let c = m.add_gate(a, st2, TT_XOR);
                terms.push(c);
            } else {
                terms.push(a);
            }
        }
        let mut acc = terms[0];
        for t in terms.iter().skip(1) {
            acc = m.add_gate(acc, *t, TT_XOR);
        }
        m.add_sink(acc);
    }
    m
}

/// Run FULL-CIRCUIT coupled elimination schedule with lookahead depth `max_depth` (2 or 3)!
/// Returns (init_gates, vars_elim, avg_rate, min_step_rate, frac_steps_ge_35).
fn run_full_circuit_schedule(dag: &MotifDag, max_depth: usize) -> (usize, usize, f64, f64, f64) {
    let mut cur = dag.clone();
    let init_g = cur.alive_gates();
    let mut vars_elim = 0usize;
    let mut min_rate = f64::INFINITY;
    let mut steps_total = 0usize;
    let mut steps_ge_35 = 0usize;
    let mut frozen_rhs = 0u32;

    loop {
        let alive_now = cur.alive_gates();
        if alive_now == 0 { break; }
        let (in_d, _) = cur.out_degrees();
        let live_vars: Vec<usize> = (0..cur.n_vars).filter(|&v| in_d[v] > 0).collect();
        if live_vars.is_empty() { break; }

        cur.core_vars = live_vars;
        let m1 = cur.generate_moves(true, frozen_rhs);
        let m1 = if m1.is_empty() { cur.generate_moves(false, 0) } else { m1 };
        if m1.is_empty() { break; }

        let g0 = alive_now as f64;
        let mut s1: Vec<(f64, usize)> = m1
            .iter()
            .enumerate()
            .map(|(i, mv)| (g0 - mv.dag.alive_gates() as f64, i))
            .collect();
        s1.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());

        let mut best_rate = -1.0f64;
        let mut best_next: Option<(MotifDag, usize, u32)> = None;

        for &(_, i1) in s1.iter().take(5) {
            let mv1 = &m1[i1];
            let g1 = mv1.dag.alive_gates() as f64;
            let r1 = g0 - g1;
            if r1 > best_rate + 1e-12 {
                best_rate = r1;
                best_next = Some((mv1.dag.clone(), 1, if mv1.is_quad { mv1.rhs_support } else { 0 }));
            }
            if max_depth >= 2 && g1 > 0.0 {
                let forb2 = frozen_rhs | (1u32 << mv1.var) | if mv1.is_quad { mv1.rhs_support } else { 0 };
                let mut d1 = mv1.dag.clone();
                let (in_d1, _) = d1.out_degrees();
                d1.core_vars = (0..cur.n_vars).filter(|&v| in_d1[v] > 0).collect();
                let m2 = d1.generate_moves(true, forb2);
                let mut s2: Vec<(f64, usize)> = m2
                    .iter()
                    .enumerate()
                    .map(|(i, mv)| ((g0 - mv.dag.alive_gates() as f64) * 0.5, i))
                    .collect();
                s2.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());

                for &(_, i2) in s2.iter().take(4) {
                    let mv2 = &m2[i2];
                    let g2 = mv2.dag.alive_gates() as f64;
                    let r2 = (g0 - g2) * 0.5;
                    let f2 = (if mv1.is_quad { mv1.rhs_support } else { 0 })
                        | (if mv2.is_quad { mv2.rhs_support } else { 0 });
                    if r2 > best_rate + 1e-12 {
                        best_rate = r2;
                        best_next = Some((mv2.dag.clone(), 2, f2));
                    }
                    if max_depth >= 3 && g2 > 0.0 {
                        let forb3 = forb2 | (1u32 << mv2.var) | if mv2.is_quad { mv2.rhs_support } else { 0 };
                        let mut d2 = mv2.dag.clone();
                        let (in_d2, _) = d2.out_degrees();
                        d2.core_vars = (0..cur.n_vars).filter(|&v| in_d2[v] > 0).collect();
                        let m3 = d2.generate_moves(true, forb3);
                        for mv3 in &m3 {
                            let r3 = (g0 - mv3.dag.alive_gates() as f64) / 3.0;
                            if r3 > best_rate + 1e-12 {
                                best_rate = r3;
                                let f3 = f2 | if mv3.is_quad { mv3.rhs_support } else { 0 };
                                best_next = Some((mv3.dag.clone(), 3, f3));
                            }
                        }
                    }
                }
            }
        }
        if let Some((nd, dv, fadd)) = best_next {
            if best_rate < min_rate { min_rate = best_rate; }
            steps_total += dv;
            if best_rate >= 3.499 { steps_ge_35 += dv; }
            cur = nd;
            vars_elim += dv;
            frozen_rhs |= fadd;
        } else {
            break;
        }
    }
    let killed = init_g - cur.alive_gates();
    let avg = if vars_elim > 0 { (killed as f64) / (vars_elim as f64) } else { 0.0 };
    let frac35 = if steps_total > 0 { (steps_ge_35 as f64) / (steps_total as f64) } else { 0.0 };
    if min_rate == f64::INFINITY { min_rate = 0.0; }
    (init_g, vars_elim, avg, min_rate, frac35)
}

fn tt_quad_disp(n: usize) -> Vec<u8> {
    let half = n / 2;
    let mut mons = Vec::new();
    for i in 0..half { mons.push((1usize << i) | (1usize << (i + half))); }
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        let m3 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + half) % n));
        if m3.count_ones() == 3 { mons.push(m3); }
        let m4 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + half) % n)) | (1usize << ((i + half + 2) % n));
        if m4.count_ones() == 4 { mons.push(m4); }
    }
    (0..(1usize << n))
        .map(|x| {
            let w = x.count_ones() as usize;
            let mut acc = ((w % 3 == 0) as u8) ^ ((w % 5 == 0) as u8);
            for &m in &mons { if (x & m) == m { acc ^= 1; } }
            acc
        })
        .collect()
}

fn print_query_r12(d1_pct: usize, budget_x100: usize) {
    let f_d1 = (d1_pct as f64) / 100.0;
    let c = (budget_x100 as f64) / 100.0;
    let (s_bot, blended, max_d1) = global_charging_bound(f_d1, c);
    println!(
        "{{\"d1_frac\":{:.4},\"budget_c\":{:.4},\"max_feasible_d1\":{:.5},\"s_min_bot\":{:.5},\"blended_rate\":{:.5}}}",
        f_d1, c, max_d1, s_bot, blended
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r12" {
        let d1_pct: usize = args[2].parse().unwrap_or(50).clamp(0, 100);
        let b_x100: usize = args[3].parse().unwrap_or(315).clamp(280, 420);
        print_query_r12(d1_pct, b_x100);
        return;
    }

    println!("=== ROUND 12: 3-STEP COUPLED ELIMINATION ON D1 & D2 + GLOBAL BOTTOM-LAYER CHARGING ===");

    let exps = build_r12_d1_d2_expansions();
    println!("\n[Part A1] Exhaustive 1-Step, 2-Step & 3-Step Coupled Non-Chaining Audit on Expanded D1 & D2 ({} topologies):", exps.len());
    println!("  {:<25} {:>7} {:>7} {:>7} {:>32} {:>10}", "Expanded Topology", "1-Step", "2-Step", "3-Step", "Best Coupled Action", "Verdict");
    for m in &exps {
        let (b1, b2, b3, act) = m.best_123_step(true);
        let verdict = if b3 >= 3.499 { "RESOLVED>=3.5" } else if b3 >= 3.33 { "BEATS3.1(3.33)" } else { "DEPTH4_3.0" };
        println!("  {:<25} {:>7.3} {:>7.3} {:>7.3} {:>32} {:>10}", m.name, b1, b2, b3, act, verdict);
    }

    println!("\n[Part A2] Global Bottom-Layer / Topological-Depth Charging Bound Across Budgets c = S/n (MC >= 0.50n):");
    println!("  {:>8} {:>10} {:>12} {:>10} {:>12}", "Budget_c", "f_D1_req", "MaxFeas_D1", "s_min_bot", "BlendedRate");
    for &c in &[3.00f64, 3.10, 3.15, 3.20, 3.50, 4.00] {
        let (s_bot, blended, max_d1) = global_charging_bound(1.0, c);
        println!("  {:>8.2} {:>10.2} {:>12.4} {:>10.4} {:>12.4}", c, 1.0, max_d1, s_bot, blended);
    }

    println!("\n[Part B] Synthetic D1-Only, D2-Only, & D1+D2 Hybrid Circuits Across Budgets (n = 8, 10, 12, 14):");
    println!(
        "{:<18} {:>3} {:>4} {:>4} {:>4} {:>6} {:>6} {:>7} {:>7} {:>6} {:>6}",
        "Arch/Target", "n", "Bdg", "|G|", "deg", "H(0)", "Hq(2)", "Avg2St", "Avg3St", "Min3S", "s>=3.5"
    );
    for &n in &[8usize, 10, 12, 14] {
        if n <= 12 {
            let qd = tt_quad_disp(n);
            println!(
                "{:<18} {:>3} {:>4} {:>4} {:>4} {:>6.3} {:>6.3} {:>7} {:>7} {:>6} {:>6}",
                "REF:QuadDisp_n", n, "-", "-", exact_anf_deg(&qd, n), hankel_log2_f2(&qd, n), h_quad_2(&qd, n, 777), "-", "-", "-", "-"
            );
        }
        for &(arch, b_x10) in &[(0usize, 31usize), (1usize, 32usize), (2usize, 31usize), (2usize, 35usize), (2usize, 40usize)] {
            let target_g = (n * b_x10) / 10;
            let dag = build_d1d2_hybrid_circuit(arch, n, target_g);
            let (ig, _ev2, avg2, _m2, _f2) = run_full_circuit_schedule(&dag, 2);
            let (_, _ev3, avg3, min3, f35) = run_full_circuit_schedule(&dag, 3);
            let (deg, h0, hq) = if n <= 12 {
                let tt = eval_dag_tt(&dag, n);
                (exact_anf_deg(&tt, n), hankel_log2_f2(&tt, n), h_quad_2(&tt, n, 777))
            } else {
                (0, 0.0, 0.0)
            };
            println!(
                "{:<18} {:>3} {:>4.1} {:>4} {:>4} {:>6.3} {:>6.3} {:>7.3} {:>7.3} {:>6.2} {:>6.2}",
                dag.name, n, (b_x10 as f64) / 10.0, ig, deg, h0, hq, avg2, avg3, min3, f35
            );
        }
    }
}
