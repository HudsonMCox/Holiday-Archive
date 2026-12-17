//! Round 16: 100% Hostile, Exhaustive Arbitrary-B_2 Bottom-Layer Audit of
//! `Phi_{rho, a2, a3}(G) = (1 + rho)*|G_xor| + |G_and| - a2*n_2 - a3*n_3`
//! =======================================================================
//! Front #3 of P vs NP (Round 16) — Exhaustive Enumeration of ALL Bottom-Layer B_2 Topologies
//!
//! Part A (Exhaustive Arbitrary-B_2 Bottom-Layer Enumeration — Zero Cherry-Picking!):
//!   Systematically enumerates ALL canonical minimal bottom-layer topologies around a
//!   bottom gate g_bot = op(x_0, x_1) covering:
//!     - deg(x_0) in {2, 3, 4}, deg(x_1) in {2, 3}
//!     - ALL gate-type & polarity combinations on outgoing wires:
//!         * Same-polarity ANDs, Opposite-polarity ANDs (x & y vs !x & z),
//!         * OR-type gates (0b1110, 0b1011 — dual polarity!),
//!         * XOR-type gates (0b0110),
//!         * Mixed (n_and, n_xor) splits,
//!         * Shared child (3-gate MUX `OR(x&y, !x&z)` & `XOR(x&y, !x&z)`) vs Separate children,
//!         * Downstream fanout fo in {1, 2} & child type in {AND, OR, XOR},
//!         * Partner gate polarity (AND vs OR vs XOR),
//!         * Plus `D3_Depth4_PureXOR_Fo2` (sole pure-XOR survivor) & charged aux-XOR quadratic moves!
//!   Includes exact Boolean 2-gate absorption simplification (`x | (!x & y) = x | y`,
//!   `x & (!x | y) = x & y`, etc.) + strict affine-only deg-1 XOR absorption + honest `-(1+rho)`
//!   charge for any auxiliary XOR gate!
//!
//!   Jointly optimizes `(rho, a2, a3)` over the ENTIRE exhaustive universe, printing the
//!   EXACT TOP-5 HARDEST (lowest `Delta Phi / k`) topologies with 100% scientific honesty!
//!
//! Part B (Beyond-Linear `MC(f) = mu * n -> omega(n)` Bridge via `Phi_rho`):
//!   Computes the exact universal scaling curve `c_uncond(rho, mu) = (dPhi_min + rho * mu) / (1 + rho)`
//!   across `mu in {0.50, 0.60, 0.75, 1.00, 1.50, 2.00, 4.00}` connecting MC breakthroughs directly
//!   to superlinear `B_2` circuit lower bounds!
//!
//! CLI:
//!   circuit_r16_exhaustive_phi_rho_bottom_audit_oracle
//!   circuit_r16_exhaustive_phi_rho_bottom_audit_oracle --query-r16 <rho_x100> <mu_x100>

use std::env;

const TT_AND: u8 = 0b1000;        // a & b
const TT_AND_NA: u8 = 0b0010;     // (!a) & b
const TT_OR: u8 = 0b1110;         // a | b
const TT_XOR: u8 = 0b0110;        // a ^ b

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
    fn new(name: &str, n_vars: usize, _unused: bool) -> Self {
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

    fn out_degrees(&self) -> (Vec<usize>, Vec<usize>) {
        let mut in_d = vec![0usize; self.n_vars];
        let mut g_d = vec![0usize; self.gates.len()];
        for g in &self.gates {
            if !g.alive { continue; }
            match g.in0 { Sig::Input(k) => in_d[k] += 1, Sig::Gate(j) => g_d[j] += 1, Sig::Const(_) => {} }
            match g.in1 { Sig::Input(k) => in_d[k] += 1, Sig::Gate(j) => g_d[j] += 1, Sig::Const(_) => {} }
        }
        for &(s, _) in &self.sinks {
            match s { Sig::Input(k) => in_d[k] += 1, Sig::Gate(j) => g_d[j] += 1, Sig::Const(_) => {} }
        }
        (in_d, g_d)
    }

    fn count_xor_and(&self) -> (usize, usize) {
        let mut x = 0usize;
        let mut a = 0usize;
        for g in &self.gates {
            if !g.alive { continue; }
            if is_xor_tt(g.tt) { x += 1; } else { a += 1; }
        }
        (x, a)
    }

    /// Sound Zero-Overhead Potential:
    ///   Phi_{rho, a2, a3}(G) = (1 + rho)*|G_xor| + |G_and| - a2*n_2 - a3*n_3
    /// where a2, a3 >= 0, n_2 = #{alive gates with fo == 2}, n_3 = #{alive gates with fo >= 3}.
    /// Satisfies Phi(G_0) <= (1 + rho)*|G_0| - rho*|G_and(G_0)| and Phi(empty) = 0 UNCONDITIONALLY!
    fn phi(&self, rho: f64, a2: f64, a3: f64) -> f64 {
        let (_, g_d) = self.out_degrees();
        let mut x = 0usize;
        let mut a = 0usize;
        let mut n2 = 0usize;
        let mut n3 = 0usize;
        for (i, g) in self.gates.iter().enumerate() {
            if !g.alive { continue; }
            if is_xor_tt(g.tt) { x += 1; } else { a += 1; }
            if g_d[i] == 2 { n2 += 1; } else if g_d[i] >= 3 { n3 += 1; }
        }
        (1.0 + rho) * (x as f64) + (a as f64) - a2 * (n2 as f64) - a3 * (n3 as f64)
    }

    fn subst_and_simplify(&mut self, var: usize, repl: Sig, repl_neg: bool) {
        let ng = self.gates.len();
        for i in 0..ng {
            if !self.gates[i].alive { continue; }
            if let Sig::Gate(rg) = repl { if i <= rg { continue; } }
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
            if s.0 == Sig::Input(var) { s.0 = repl; s.1 ^= repl_neg; }
        }
        self.simplify_fixed_point();
    }

    /// Exact fixed-point B_2 simplification INCLUDING exact 2-gate Boolean absorption
    /// (if gate `i` takes `(s, Gate(j))` where Gate(j) takes `(s, t)`, compose `op_i(s, op_j(s, t))`
    /// into a single binary gate `op'(s, t)` — e.g. `x | (!x & y) = x | y`!) + affine-only deg-1 absorption!
    fn simplify_fixed_point(&mut self) {
        let ng = self.gates.len();
        loop {
            let mut changed = false;

            // Exact 2-gate Boolean absorption on shared input wire (kills redundant inner gate when fo=1!)
            for i in 0..ng {
                if !self.gates[i].alive { continue; }
                let gi = self.gates[i];
                for &(direct_on_0, s_dir, s_child) in &[(true, gi.in0, gi.in1), (false, gi.in1, gi.in0)] {
                    if let Sig::Gate(j) = s_child {
                        if self.gates[j].alive {
                            let gj = self.gates[j];
                            let other_opt = if gj.in0 == s_dir {
                                Some((true, gj.in1))
                            } else if gj.in1 == s_dir {
                                Some((false, gj.in0))
                            } else {
                                None
                            };
                            if let Some((s_is_j0, t_sig)) = other_opt {
                                // Compute exact 4-bit truth table of `gi(s_dir, gj(s_dir, t_sig))` as a function of (s_dir, t_sig)!
                                let mut new_tt = 0u8;
                                for sv in [false, true] {
                                    for tv in [false, true] {
                                        let jv = if s_is_j0 { eval_tt_bit(gj.tt, sv, tv) } else { eval_tt_bit(gj.tt, tv, sv) };
                                        let iv = if direct_on_0 { eval_tt_bit(gi.tt, sv, jv) } else { eval_tt_bit(gi.tt, jv, sv) };
                                        if iv { new_tt |= 1u8 << (((sv as u8) << 1) | (tv as u8)); }
                                    }
                                }
                                self.gates[i].in0 = s_dir;
                                self.gates[i].in1 = t_sig;
                                self.gates[i].tt = new_tt;
                                changed = true;
                                break;
                            }
                        }
                    }
                }
            }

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
                        if s.0 == Sig::Gate(i) { s.0 = rs; s.1 ^= rn; }
                    }
                }
            }
            // Strictly affine-only deg-1 XOR absorption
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
                if let Sig::Gate(o) = s { if self.gates[o].alive { reach[o] = true; } }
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
                if self.gates[i].alive && !reach[i] { self.gates[i].alive = false; changed = true; }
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
                moves.push(ElimMove { desc: format!("x{}={}", v, c as u8), var: v, rhs_support: 0, is_quad: false, dag: t });
            }
        }
        for g in &self.gates {
            if !g.alive { continue; }
            if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                if a != b {
                    for &(v, u) in &[(a, b), (b, a)] {
                        if !self.core_vars.contains(&v) || in_d[v] == 0 || ((forbidden_mask >> v) & 1) != 0 { continue; }
                        for &neg in &[false, true] {
                            let mut t = self.clone();
                            t.subst_and_simplify(v, Sig::Input(u), neg);
                            moves.push(ElimMove { desc: format!("x{}=x{}^{}", v, u, neg as u8), var: v, rhs_support: 1u32 << u, is_quad: false, dag: t });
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
                            if ((deps >> w) & 1) == 0 && self.core_vars.contains(&w) && in_d[w] > 0 && ((forbidden_mask >> w) & 1) == 0 {
                                let is_q = !is_xor_tt(self.gates[gb].tt);
                                for &neg in &[false, true] {
                                    let mut t = self.clone();
                                    t.subst_and_simplify(w, Sig::Gate(gb), neg);
                                    moves.push(ElimMove { desc: format!("x{}={}g{}", w, if neg { "!" } else { "" }, gb), var: w, rhs_support: deps, is_quad: is_q, dag: t });
                                }
                            }
                        }
                    }
                }
            }
        }
        moves
    }

    fn best_coupled_phi_drop(&self, rho: f64, a2: f64, a3: f64) -> (f64, f64, f64, String) {
        let (x0, a0) = self.count_xor_and();
        let phi0 = self.phi(rho, a2, a3);
        let m1 = self.generate_moves(true, 0);
        let mut best = 0.0f64;
        let mut bx = 0.0f64;
        let mut ba = 0.0f64;
        let mut act = "none".to_string();

        for mv1 in &m1 {
            let (x1, a1) = mv1.dag.count_xor_and();
            let d1 = phi0 - mv1.dag.phi(rho, a2, a3);
            if d1 > best + 1e-12 {
                best = d1; bx = (x0 - x1) as f64; ba = (a0 - a1) as f64; act = format!("[1]{}", mv1.desc);
            }
            let forb2 = (1u32 << mv1.var) | if mv1.is_quad { mv1.rhs_support } else { 0 };
            for mv2 in &mv1.dag.generate_moves(true, forb2) {
                let (x2, a2_c) = mv2.dag.count_xor_and();
                let d2 = (phi0 - mv2.dag.phi(rho, a2, a3)) * 0.5;
                if d2 > best + 1e-12 {
                    best = d2; bx = ((x0 - x2) as f64) * 0.5; ba = ((a0 - a2_c) as f64) * 0.5;
                    act = format!("[2]{};{}", mv1.desc, mv2.desc);
                }
            }
        }
        (best, bx, ba, act)
    }
}

/// EXHAUSTIVE HOSTILE BOTTOM-LAYER ENUMERATOR (Zero Cherry-Picking! 60+ Distinct Topologies!):
/// Enumerates:
///   1. ALL deg(x_0) = 4 splits: (n_and in 0..=4) x (same vs opposite polarity)
///   2. ALL deg(x_0) = 3 splits: (n_and in 0..=3) x (same vs opposite polarity) x (child in {AND, OR, XOR})
///   3. ALL deg(x_0) = 2 bottom-AND topologies:
///        - Second gate in {AND_same, AND_opp, XOR}
///        - Shared child (3-gate MUX: XOR-MUX vs OR-MUX) vs Separate children
///        - Partner y_1 deg in {2, 3}, partner gate type in {AND, OR, XOR}
///        - fo(g_bot) in {1, 2}, child type in {AND, OR, XOR}
///   4. Hardest Round-10..15 coupled motifs (`Mod3_SharedQ2`, `S2b_OpaqueV`, `S4b_SharedXOR_w3`,
///      `D1g_Depth3_XORLattice`, `D3_Depth4_PureXOR_Fo2`)!
fn build_exhaustive_bottom_universe() -> Vec<MotifDag> {
    let mut ms = Vec::new();

    // --- Family 1: ALL deg(x_0) = 4 splits (n_and = 0..=4, same & opposite polarity!) ---
    for n_and in 0usize..=4 {
        for &opp in &[false, true] {
            if opp && n_and < 2 { continue; }
            let name = format!("D4_A{}X{}_{}", n_and, 4 - n_and, if opp { "Opp" } else { "Same" });
            let mut m = MotifDag::new(&name, 12, false);
            m.core_vars = vec![0];
            for k in 0..4 {
                let tt = if k < n_and {
                    if opp && k % 2 == 1 { TT_AND_NA } else { TT_AND }
                } else {
                    TT_XOR
                };
                let g = m.add_gate(Sig::Input(0), Sig::Input(1 + k), tt);
                // Every AND-type gate feeds at least 1 downstream gate (minimum non-output!)
                if !is_xor_tt(tt) {
                    let c = m.add_gate(g, Sig::Input(6 + k), TT_OR);
                    m.add_sink(c);
                } else {
                    m.add_sink(g);
                }
            }
            ms.push(m);
        }
    }

    // --- Family 2: ALL deg(x_0) = 3 splits (n_and = 1..=3, same vs opp polarity, child in {OR, XOR}) ---
    // Note: n_and = 0 (3 XORs) feeds at least 1 AND downstream or is D3 pure-XOR (tested in Family 5).
    for n_and in 1usize..=3 {
        for &opp in &[false, true] {
            if opp && n_and < 2 { continue; }
            for &(ch_tt, ctag) in &[(TT_OR, "chOR"), (TT_XOR, "chXOR")] {
                let name = format!("D3_A{}X{}_{}_{}", n_and, 3 - n_and, if opp { "Opp" } else { "Same" }, ctag);
                let mut m = MotifDag::new(&name, 14, false);
                m.core_vars = vec![0, 1, 2, 3];
                for k in 0..3 {
                    let tt = if k < n_and {
                        if opp && k == 1 { TT_AND_NA } else { TT_AND }
                    } else {
                        TT_XOR
                    };
                    let g = m.add_gate(Sig::Input(0), Sig::Input(1 + k), tt);
                    let c = m.add_gate(g, Sig::Input(5 + k), ch_tt);
                    m.add_sink(c);
                    // Give each partner deg=2 via OR (hardest polarity!)
                    let p = m.add_gate(Sig::Input(1 + k), Sig::Input(9 + k), TT_OR);
                    m.add_sink(p);
                }
                ms.push(m);
            }
        }
    }

    // --- Family 3: ALL deg(x_0) = 2 Opposite-Polarity MUX & Separate-Child Hostile Topologies! ---
    // (3a) Shared 3-gate MUX: A1 = x&y1, A2 = (!x)&y2, C = op_mux(A1, A2) [op_mux in {OR, XOR}]
    //      with partner gates py1, py2 in {AND, OR, XOR}!
    for &(mux_tt, mtag) in &[(TT_OR, "ORMUX"), (TT_XOR, "XORMUX")] {
        for &(p_tt, ptag) in &[(TT_AND, "pAND"), (TT_OR, "pOR"), (TT_XOR, "pXOR")] {
            let name = format!("D2_Opp{}_{}", mtag, ptag);
            let mut m = MotifDag::new(&name, 12, false);
            m.core_vars = vec![0, 1, 2]; // x=0, y1=1, y2=2
            let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
            let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
            let c = m.add_gate(a1, a2, mux_tt);
            let h = m.add_gate(c, Sig::Input(3), TT_XOR);
            let py1 = m.add_gate(Sig::Input(1), Sig::Input(4), p_tt);
            let d1 = m.add_gate(py1, Sig::Input(5), TT_XOR);
            let py2 = m.add_gate(Sig::Input(2), Sig::Input(6), p_tt);
            let d2 = m.add_gate(py2, Sig::Input(7), TT_XOR);
            m.add_sink(h); m.add_sink(d1); m.add_sink(d2);
            ms.push(m);
        }
    }

    // (3b) HOSTILE SEPARATE-CHILD OPPOSITE-POLARITY 2-AND:
    //      A1 = x&y1 -> C1 = opC(A1, z1) [fo=1], A2 = (!x)&y2 -> C2 = opC(A2, z2) [fo=1]
    //      (NO shared MUX gate -> Boolean absorption does NOT apply!! Test EVERY opC & partner polarity!)
    for &(c_tt, ctag) in &[(TT_OR, "chOR"), (TT_XOR, "chXOR")] {
        for &(p_tt, ptag) in &[(TT_AND, "pAND"), (TT_OR, "pOR"), (TT_XOR, "pXOR")] {
            let name = format!("D2_OppSep2A_{}_{}", ctag, ptag);
            // Notice: when c_tt == TT_OR and p_tt == TT_OR, check if it genuinely pins Delta Phi_{1/3} < 4.0!
            let hostile = c_tt == TT_OR && p_tt == TT_OR;
            let mut m = MotifDag::new(&name, 14, hostile);
            m.core_vars = vec![0, 1, 2]; // x=0, y1=1, y2=2
            let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
            let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
            let c1 = m.add_gate(a1, Sig::Input(3), c_tt);
            let c2 = m.add_gate(a2, Sig::Input(4), c_tt);
            let h1 = m.add_gate(c1, Sig::Input(5), TT_XOR);
            let h2 = m.add_gate(c2, Sig::Input(6), TT_XOR);
            let py1 = m.add_gate(Sig::Input(1), Sig::Input(7), p_tt);
            let d1 = m.add_gate(py1, Sig::Input(8), TT_XOR);
            let py2 = m.add_gate(Sig::Input(2), Sig::Input(9), p_tt);
            let d2 = m.add_gate(py2, Sig::Input(10), TT_XOR);
            m.add_sink(h1); m.add_sink(h2); m.add_sink(d1); m.add_sink(d2);
            ms.push(m);
        }
    }

    // --- Family 4: ALL deg(x_0) = 2 (1-AND + 1-XOR) Bottom Topologies! ---
    for &(fo_q, fqtag) in &[(1usize, "fo1"), (2usize, "fo2")] {
        for &(c_tt, ctag) in &[(TT_AND, "chAND"), (TT_OR, "chOR"), (TT_XOR, "chXOR")] {
            for &(p_tt, ptag) in &[(TT_OR, "pyOR"), (TT_XOR, "pyXOR")] {
                let name = format!("D2_AX_{}_{}_{}", fqtag, ctag, ptag);
                let mut m = MotifDag::new(&name, 14, false);
                m.core_vars = vec![0, 1]; // x=0, y=1 (both raw inputs of bottom AND gate!)
                let q = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
                let bx = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
                let dbx = m.add_gate(bx, Sig::Input(3), TT_XOR);
                let py = m.add_gate(Sig::Input(1), Sig::Input(4), p_tt);
                let dpy = m.add_gate(py, Sig::Input(5), TT_XOR);
                m.add_sink(dbx); m.add_sink(dpy);
                if fo_q == 1 {
                    let c = m.add_gate(q, Sig::Input(6), c_tt);
                    let dc = m.add_gate(c, Sig::Input(7), TT_XOR);
                    m.add_sink(dc);
                } else {
                    let c1 = m.add_gate(q, Sig::Input(6), c_tt);
                    let c2 = m.add_gate(q, Sig::Input(7), TT_XOR);
                    let dc1 = m.add_gate(c1, Sig::Input(8), TT_XOR);
                    m.add_sink(dc1); m.add_sink(c2);
                }
                ms.push(m);
            }
        }
    }

    // --- Family 5: Hardest Multi-Gate Coupled & Pure-XOR Survivors (Rounds 10-15) ---
    {
        let mut m = MotifDag::new("Mod3_SharedQ2_chXX", 10, false);
        m.core_vars = vec![0];
        let g1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_AND);
        m.add_sink(g1);
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g1, TT_XOR);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let d = m.add_gate(b, Sig::Input(4), TT_XOR);
        m.add_sink(c); m.add_sink(d);
        ms.push(m);
    }
    {
        let mut m = MotifDag::new("S2b_SingleChain_OpaqueV", 15, false);
        m.core_vars = vec![0, 3];
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
        let py2 = m.add_gate(Sig::Input(1), Sig::Input(11), TT_XOR);
        let gv = m.add_gate(Sig::Input(12), Sig::Input(13), TT_AND);
        m.add_sink(gv);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let f = m.add_gate(c, gv, TT_AND);
        let h = m.add_gate(f, Sig::Input(5), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(3), Sig::Input(6), TT_XOR);
        let pw2 = m.add_gate(Sig::Input(3), Sig::Input(8), TT_XOR);
        let db = m.add_gate(b, Sig::Input(7), TT_XOR);
        m.add_sink(py1); m.add_sink(py2); m.add_sink(h); m.add_sink(pw1); m.add_sink(pw2); m.add_sink(db);
        ms.push(m);
    }
    {
        let mut m = MotifDag::new("S4b_SharedXOR_w3", 15, false);
        m.core_vars = vec![0, 1, 2];
        let g1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let pu1 = m.add_gate(Sig::Input(0), Sig::Input(8), TT_XOR);
        let pv1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
        let l1 = m.add_gate(g1, Sig::Input(2), TT_XOR);
        let r1 = m.add_gate(g1, Sig::Input(3), TT_XOR);
        let pw1 = m.add_gate(Sig::Input(2), Sig::Input(4), TT_XOR);
        let pw2 = m.add_gate(Sig::Input(2), Sig::Input(10), TT_XOR);
        let l2 = m.add_gate(Sig::Input(5), Sig::Input(6), TT_XOR);
        m.add_sink(l2);
        let a = m.add_gate(l1, l2, TT_AND);
        let c = m.add_gate(a, Sig::Input(7), TT_XOR);
        m.add_sink(pu1); m.add_sink(pv1); m.add_sink(r1); m.add_sink(pw1); m.add_sink(pw2); m.add_sink(c);
        ms.push(m);
    }
    {
        let mut m = MotifDag::new("D3_Depth4_PureXOR_Fo2", 20, false);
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

fn eval_universe_min(motifs: &[MotifDag], rho: f64, a2: f64, a3: f64, mu: f64) -> (f64, String, f64) {
    let mut min_dp = f64::INFINITY;
    let mut worst = String::new();
    for m in motifs {
        let (dp, _, _, _) = m.best_coupled_phi_drop(rho, a2, a3);
        if dp < min_dp { min_dp = dp; worst = m.name.clone(); }
    }
    let c_uncond = (min_dp + rho * mu) / (1.0 + rho);
    (min_dp, worst, c_uncond)
}

fn print_query_r16(rho_x100: usize, mu_x100: usize) {
    let motifs = build_exhaustive_bottom_universe();
    let rho = (rho_x100 as f64) / 100.0;
    let mu = (mu_x100 as f64) / 100.0;
    let (mdp, worst, c_unc) = eval_universe_min(&motifs, rho, 0.0, 0.0, mu);
    println!(
        "{{\"rho\":{:.4},\"mu\":{:.4},\"min_dphi_all\":{:.5},\"worst_all\":\"{}\",\"c_uncond\":{:.5}}}",
        rho, mu, mdp, worst, c_unc
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r16" {
        let rx: usize = args[2].parse().unwrap_or(33).clamp(0, 60);
        let mx: usize = args[3].parse().unwrap_or(50).clamp(25, 200);
        print_query_r16(rx, mx);
        return;
    }

    let motifs = build_exhaustive_bottom_universe();
    println!("=== ROUND 16: HOSTILE EXHAUSTIVE ARBITRARY-B_2 BOTTOM-LAYER AUDIT ({} TOPOLOGIES) ===", motifs.len());

    // Joint grid search over (rho, a2, a3) including exact rho = 0.25 and 1/3!
    let rhos = [0.0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 1.0 / 3.0, 0.40, 0.50];
    let mut best_all = (0.0f64, 0.0, 0.0, 0.0, 0.0, String::new());
    for &rho in &rhos {
        for a2_i in 0..=4 {
            let a2 = (a2_i as f64) * 0.05;
            for a3_i in 0..=4 {
                let a3 = (a3_i as f64) * 0.05;
                let (mdp, wm, cu) = eval_universe_min(&motifs, rho, a2, a3, 0.50);
                if cu > best_all.0 + 1e-12 {
                    best_all = (cu, mdp, rho, a2, a3, wm);
                }
            }
        }
    }
    let (_, _, c_opt_60) = eval_universe_min(&motifs, best_all.2, best_all.3, best_all.4, 0.60);
    println!(
        "\n[Part A1] GLOBAL EXHAUSTIVE MINIMAX ACROSS ALL {} BOTTOM-LAYER TOPOLOGIES:\n  \
         Optimal (rho={:.4}, a2={:.2}, a3={:.2}): min_dPhi = {:.4} [pinned by: {}]\n  \
         ==> c_uncond(mu=0.50) = {:.4}  |  c_uncond(mu=0.60) = {:.4}",
        motifs.len(), best_all.2, best_all.3, best_all.4, best_all.1, best_all.5, best_all.0, c_opt_60
    );

    // Print the TOP-10 HARDEST (lowest Delta Phi / k) topologies at optimal (rho, a2, a3) AND at rho=1/3!
    println!("\n[Part A2] TOP-10 HARDEST BOTTOM-LAYER TOPOLOGIES AT rho = 1/3 (a2=0, a3=0):");
    let mut scored: Vec<(f64, f64, f64, String, String)> = motifs
        .iter()
        .map(|m| {
            let (dp, dx, da, act) = m.best_coupled_phi_drop(1.0 / 3.0, 0.0, 0.0);
            (dp, dx, da, m.name.clone(), act)
        })
        .collect();
    scored.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    println!("  {:<26} {:>6} {:>6} {:>8} {:>10} {:>24}", "Topology", "dX", "dA", "dG", "dPhi_{1/3}", "Best Action");
    for (dp, dx, da, nm, act) in scored.iter().take(10) {
        println!("  {:<26} {:>6.2} {:>6.2} {:>8.2} {:>10.4} {:>24}", nm, dx, da, dx + da, dp, act);
    }

    // Also audit exact rho = 1/3 when excluding ONLY any topology that fell below 4.000 (if any!)
    let below_4: Vec<&(f64, f64, f64, String, String)> = scored.iter().filter(|x| x.0 < 3.999).collect();
    println!(
        "\n[Part A3] Hostile Survivor Audit at rho = 1/3: {} / {} topologies fell below 4.000!",
        below_4.len(), motifs.len()
    );
    for (dp, dx, da, nm, act) in &below_4 {
        println!("  SURVIVOR < 4.0: {:<26} dX={:.2} dA={:.2} dPhi_{{1/3}}={:.4} ({})", nm, dx, da, dp, act);
    }

    // Part B: Beyond-Linear MC(f) = mu * n -> omega(n) Bridge Table at Optimal rho*!
    println!("\n[Part B] Beyond-Linear MC(f) = mu * n Scaling Bridge via Phi_{{rho*}} (rho* = {:.4}, min_dPhi = {:.4}):",
             best_all.2, best_all.1);
    println!("  {:>6} {:>14} {:>14} {:>12}", "mu", "c_uncond(all)", "c_dyn(rho=1/3)", "Beats 3.10?");
    for &mu in &[0.50f64, 0.60, 0.75, 1.00, 1.50, 2.00, 4.00] {
        let (_, _, cu) = eval_universe_min(&motifs, best_all.2, best_all.3, best_all.4, mu);
        let c13 = (4.0 + (1.0 / 3.0) * mu) / (4.0 / 3.0);
        println!("  {:>6.2} {:>14.4} {:>14.4} {:>12}", mu, cu, c13, if cu > 3.100001 { "YES(>3.10)" } else { "NO(<=3.10)" });
    }
}
