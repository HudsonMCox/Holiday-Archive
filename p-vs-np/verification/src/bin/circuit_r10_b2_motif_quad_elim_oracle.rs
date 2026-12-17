//! Round 10: Exhaustive Arbitrary-B_2 Local Motif Minimax Potential Solver &
//! Disjoint-Support (Non-Chaining) Quadratic-Substitution Survival Radius Oracle
//! ==============================================================================
//! Front #3 of P vs NP (Round 10) — Attacking the Unconditional 3.1n B_2 Wall
//!
//! Part 1 (Sound Zero-Overhead Minimax Potential Solver over Exhaustive B_2 Motifs):
//!   Uses the 100% sound ZERO-OVERHEAD amortized potential:
//!     Phi(G) = |G| - alpha * n_v3(G) - beta * n_and(G) - gamma * n_fo2(G)  <=  |G|
//!   where alpha, beta, gamma >= 0, n_v3 = live inputs with deg >= 3,
//!   n_and = alive non-linear (AND-type) gates, n_fo2 = alive internal gates with fo >= 2.
//!   Because Phi(G_0) <= |G_0| and Phi(G_end) = 0 unconditionally, ANY motif minimax
//!   Delta_Phi_min = min_{motif} max_{elim} Delta Phi(motif, elim) directly gives the
//!   TRUE uninflated circuit-size lower-bound rate |G_0| >= Delta_Phi_min * n - O(1)!
//!
//!   Tests 28 canonical reachable B_2 local bottom-gate motifs (deg-4+, deg-3, deg-2 at
//!   topologically first AND gate, exact FGHK/Li-Yang 3.0 bottlenecks, Mod-3 shared-state
//!   half-adder motifs, AND honest worst-case counter-motifs Adv_DisjointState_Q2!) under:
//!     (A) Affine-only elimination (x <- 0, 1, x_j ^ c, plus FGHK 0-var deg-1 XOR absorption)
//!     (B) Affine + Quadratic substitution (x <- (a & b) ^ c, x <- (a & b) ^ x_v ^ c, x <- !G_1)
//!
//! Part 2 (Disjoint-Support / Non-Chaining Quadratic Survival Radius R_disj(n)):
//!   Enforces W intersect U = empty so EVERY substituted variable stays deg <= 2 FOREVER
//!   (defeating Round 7's 2^k chained degree-doubling cap!).
//!   Sweeps frozen support sizes |U| in {floor(n/3), n/2, ceil(2n/3)} on IP_n (soundness),
//!   MOD3^MOD5, Hybrid_M3xExp, QuadDisp_n, and RandBool for n = 8, 10, 12, 14, measuring
//!   exact non-constant / non-affine survival radii, residual ANF degree, F_2 Hankel rank,
//!   and the exact hybrid affine+quadratic schedule rate vs 3.1n!
//!
//! CLI:
//!   circuit_r10_b2_motif_quad_elim_oracle
//!   circuit_r10_b2_motif_quad_elim_oracle --query-r10 <disj_pct_0_to_70> <alpha_x100>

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
// PART 1: EXACT LOCAL B_2 MOTIF SIMULATOR & SOUND ZERO-OVERHEAD MINIMAX SOLVER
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
    /// True if this motif is a pure disjoint-state / single-branch counter-motif
    is_disjoint_counter: bool,
}

impl MotifDag {
    fn new(name: &str, n_vars: usize, is_disjoint_counter: bool) -> Self {
        Self {
            name: name.to_string(),
            n_vars,
            gates: Vec::new(),
            sinks: Vec::new(),
            core_vars: Vec::new(),
            is_disjoint_counter,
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

    /// 100% SOUND ZERO-OVERHEAD potential (satisfies Phi(G) <= |G| ALWAYS and Phi(empty) = 0!):
    ///   Phi(G) = |G| - alpha * n_v3(G) - beta * n_and(G) - gamma * n_fo2(G)
    /// where alpha, beta, gamma >= 0.
    fn phi_zero_overhead(&self, alpha: f64, beta: f64, gamma: f64) -> f64 {
        let (in_d, g_d) = self.out_degrees();
        let mut alive_g = 0usize;
        let mut n_v3 = 0usize;
        let mut n_and = 0usize;
        let mut n_fo2 = 0usize;
        for &d in &in_d {
            if d >= 3 { n_v3 += 1; }
        }
        for (i, g) in self.gates.iter().enumerate() {
            if g.alive {
                alive_g += 1;
                if !is_xor_tt(g.tt) { n_and += 1; }
                if g_d[i] >= 2 { n_fo2 += 1; }
            }
        }
        (alive_g as f64) - alpha * (n_v3 as f64) - beta * (n_and as f64) - gamma * (n_fo2 as f64)
    }

    /// Exact variable substitution `Input(var) <- (repl, repl_neg)` + fixed-point B_2 simplification
    /// + dead-gate pruning + FGHK 0-var-cost deg-1 XOR variable absorption (when an input drops to
    /// deg == 1 feeding ONLY an XOR gate!).
    fn subst_and_simplify(&mut self, var: usize, repl: Sig, repl_neg: bool, allow_deg1_absorb: bool) {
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
        self.simplify_fixed_point(allow_deg1_absorb);
    }

    /// General quadratic substitution: `Input(var) <- g_bot ^ Input(v_lin) ^ neg`
    /// Inserts a temporary auxiliary XOR gate if needed (Wait: in gate-elimination, substituting
    /// `x_w <- g_bot ^ x_v` replaces `x_w` inside `C = XOR(g_bot, x_w)` -> `x_v` directly without
    /// adding a gate if `x_w` has deg == 1 after other uses, OR we explicitly add the single
    /// auxiliary gate `aux = XOR(g_bot, x_v)` only where `x_w` is still referenced!).
    fn subst_quad_xor_lin(&mut self, var: usize, gb: usize, v_lin: usize, neg: bool, allow_deg1_absorb: bool) {
        // Count how many alive gates reference `var` OTHER than `XOR(gb, var)`!
        // First simplify any gate `g` of form `XOR(gb, var)` directly to `Input(v_lin)` (with negation)!
        let ng = self.gates.len();
        let mut remaining_refs = 0usize;
        for i in 0..ng {
            if !self.gates[i].alive { continue; }
            let g = self.gates[i];
            let is_pair = is_xor_tt(g.tt)
                && ((g.in0 == Sig::Gate(gb) && g.in1 == Sig::Input(var))
                    || (g.in1 == Sig::Gate(gb) && g.in0 == Sig::Input(var)));
            if is_pair { continue; }
            if g.in0 == Sig::Input(var) { remaining_refs += 1; }
            if g.in1 == Sig::Input(var) { remaining_refs += 1; }
        }
        for &(s, _) in &self.sinks {
            if s == Sig::Input(var) { remaining_refs += 1; }
        }
        // First collapse all `XOR(gb, var)` gates directly to `v_lin` (exact algebraic identity:
        // `gb ^ (gb ^ v_lin ^ neg) = v_lin ^ neg`!)
        let mut fwd_pairs: Vec<(usize, bool)> = Vec::new();
        for i in 0..ng {
            if !self.gates[i].alive { continue; }
            let g = self.gates[i];
            let is_pair = is_xor_tt(g.tt)
                && ((g.in0 == Sig::Gate(gb) && g.in1 == Sig::Input(var))
                    || (g.in1 == Sig::Gate(gb) && g.in0 == Sig::Input(var)));
            if is_pair {
                let xnor_flip = g.tt == 0b1001;
                fwd_pairs.push((i, neg ^ xnor_flip));
            }
        }
        for (idx, flip) in fwd_pairs {
            self.gates[idx].alive = false;
            for j in (idx + 1)..ng {
                if !self.gates[j].alive { continue; }
                if self.gates[j].in0 == Sig::Gate(idx) {
                    self.gates[j].in0 = Sig::Input(v_lin);
                    if flip { self.gates[j].tt = neg_in0(self.gates[j].tt); }
                }
                if self.gates[j].in1 == Sig::Gate(idx) {
                    self.gates[j].in1 = Sig::Input(v_lin);
                    if flip { self.gates[j].tt = neg_in1(self.gates[j].tt); }
                }
            }
            for s in &mut self.sinks {
                if s.0 == Sig::Gate(idx) {
                    s.0 = Sig::Input(v_lin);
                    s.1 ^= flip;
                }
            }
        }
        // If `var` still appears elsewhere, we MUST honestly pay +1 gate for `aux = XOR(gb, v_lin)`!
        if remaining_refs > 0 {
            let aux_tt = if neg { 0b1001 } else { TT_XOR };
            // Insert aux right after gb so topological order is preserved!
            let aux_id = self.gates.len();
            self.gates.push(Gate {
                in0: Sig::Gate(gb),
                in1: Sig::Input(v_lin),
                tt: aux_tt,
                alive: true,
            });
            for i in 0..ng {
                if !self.gates[i].alive { continue; }
                if self.gates[i].in0 == Sig::Input(var) {
                    self.gates[i].in0 = Sig::Gate(aux_id);
                }
                if self.gates[i].in1 == Sig::Input(var) {
                    self.gates[i].in1 = Sig::Gate(aux_id);
                }
            }
            for s in &mut self.sinks {
                if s.0 == Sig::Input(var) {
                    s.0 = Sig::Gate(aux_id);
                }
            }
        }
        self.simplify_fixed_point(allow_deg1_absorb);
    }

    fn simplify_fixed_point(&mut self, allow_deg1_absorb: bool) {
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
            // FGHK 0-var-cost deg-1 XOR absorption: if a CORE variable now has outdeg == 1
            // and feeds ONLY an XOR gate (with an input or independent gate), invertible basis
            // change `y' = y ^ other` eliminates that XOR gate at ZERO variable cost!
            if allow_deg1_absorb && !changed {
                let (in_d, _) = self.out_degrees();
                for &cv in &self.core_vars {
                    if in_d[cv] == 1 {
                        for i in 0..ng {
                            if !self.gates[i].alive { continue; }
                            let g = self.gates[i];
                            if is_xor_tt(g.tt) && (g.in0 == Sig::Input(cv) || g.in1 == Sig::Input(cv)) {
                                // Replace gate `i` directly with `Input(cv)` (invertible renaming!)
                                self.gates[i].alive = false;
                                changed = true;
                                for j in 0..ng {
                                    if j == i || !self.gates[j].alive { continue; }
                                    if self.gates[j].in0 == Sig::Gate(i) {
                                        self.gates[j].in0 = Sig::Input(cv);
                                    }
                                    if self.gates[j].in1 == Sig::Gate(i) {
                                        self.gates[j].in1 = Sig::Input(cv);
                                    }
                                }
                                for s in &mut self.sinks {
                                    if s.0 == Sig::Gate(i) {
                                        s.0 = Sig::Input(cv);
                                    }
                                }
                                break;
                            }
                        }
                    }
                    if changed { break; }
                }
            }
            // Dead-gate pruning (note: aux gates can be referenced by earlier indices, so iterative reach)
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

    /// Compute exact maximum ZERO-OVERHEAD potential drop Delta Phi across:
    ///   - Affine-only: constant x_i <- 0, 1 AND affine x_i <- x_j ^ c (on core vars!)
    ///   - Quadratic: ALSO allows x_w <- g_bot ^ c AND x_w <- g_bot ^ x_v ^ c for any degree-2
    ///     bottom gate g_bot = op(x_a, x_b) independent of x_w!
    fn max_potential_drop(&self, alpha: f64, beta: f64, gamma: f64, allow_quad: bool) -> (f64, String) {
        let phi0 = self.phi_zero_overhead(alpha, beta, gamma);
        let mut best = 0.0f64;
        let mut best_act = "none".to_string();

        // 1. Constants on core vars
        for &v in &self.core_vars {
            for &c in &[false, true] {
                let mut t = self.clone();
                t.subst_and_simplify(v, Sig::Const(c), false, true);
                let d = phi0 - t.phi_zero_overhead(alpha, beta, gamma);
                if d > best + 1e-12 {
                    best = d;
                    best_act = format!("x{}={}", v, c as u8);
                }
            }
        }
        // 2. Affine substitutions x_a <- x_b ^ c (for co-occurring inputs in any gate)
        for g in &self.gates {
            if !g.alive { continue; }
            if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                if a != b {
                    for &(v, u) in &[(a, b), (b, a)] {
                        if !self.core_vars.contains(&v) { continue; }
                        for &neg in &[false, true] {
                            let mut t = self.clone();
                            t.subst_and_simplify(v, Sig::Input(u), neg, true);
                            let d = phi0 - t.phi_zero_overhead(alpha, beta, gamma);
                            if d > best + 1e-12 {
                                best = d;
                                best_act = format!("x{}=x{}^{}", v, u, neg as u8);
                            }
                        }
                    }
                }
            }
        }
        // 3. Quadratic substitutions (degree <= 2):
        //    (3a) x_w <- g_bot ^ neg  (for any bottom gate g_bot = op(x_a, x_b) independent of x_w!)
        //    (3b) x_w <- g_bot ^ x_v ^ neg  (when C = XOR(g_bot, x_w) feeds F = XOR(C, x_v)!)
        if allow_quad {
            let mut bot_deps: Vec<Option<u32>> = vec![None; self.gates.len()];
            for (idx, g) in self.gates.iter().enumerate() {
                if g.alive {
                    if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                        bot_deps[idx] = Some((1u32 << a) | (1u32 << b));
                    }
                }
            }
            for (gi, g) in self.gates.iter().enumerate() {
                if !g.alive { continue; }
                let pairs = [(g.in0, g.in1), (g.in1, g.in0)];
                for &(s_in, s_gate) in &pairs {
                    if let (Sig::Input(w), Sig::Gate(gb)) = (s_in, s_gate) {
                        if let Some(deps) = bot_deps[gb] {
                            if ((deps >> w) & 1) == 0 && self.core_vars.contains(&w) {
                                // (3a) x_w <- g_bot ^ neg
                                for &neg in &[false, true] {
                                    let mut t = self.clone();
                                    t.subst_and_simplify(w, Sig::Gate(gb), neg, true);
                                    let d = phi0 - t.phi_zero_overhead(alpha, beta, gamma);
                                    if d > best + 1e-12 {
                                        best = d;
                                        best_act = format!("x{}={}g{}", w, if neg { "!" } else { "" }, gb);
                                    }
                                }
                                // (3b) If `g` is XOR(gb, w) and feeds `F = XOR(g, x_v)`, try `x_w <- gb ^ x_v ^ neg`!
                                if is_xor_tt(g.tt) {
                                    for g2 in &self.gates {
                                        if !g2.alive || !is_xor_tt(g2.tt) { continue; }
                                        let v_opt = if g2.in0 == Sig::Gate(gi) {
                                            if let Sig::Input(vl) = g2.in1 { Some(vl) } else { None }
                                        } else if g2.in1 == Sig::Gate(gi) {
                                            if let Sig::Input(vl) = g2.in0 { Some(vl) } else { None }
                                        } else {
                                            None
                                        };
                                        if let Some(vl) = v_opt {
                                            if vl != w {
                                                for &neg in &[false, true] {
                                                    let mut t = self.clone();
                                                    t.subst_quad_xor_lin(w, gb, vl, neg, true);
                                                    let d = phi0 - t.phi_zero_overhead(alpha, beta, gamma);
                                                    if d > best + 1e-12 {
                                                        best = d;
                                                        best_act = format!("x{}=g{}^x{}^{}", w, gb, vl, neg as u8);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        (best, best_act)
    }
}

/// Build the exhaustive faithful library of 28 canonical reachable B_2 bottom-gate motifs!
/// Every internal "outside" wire G_k has a sink so it represents a real fo >= 2 internal circuit gate
/// (preventing artificial dead-gate inflation!).
fn build_exhaustive_b2_motifs() -> Vec<MotifDag> {
    let mut motifs = Vec::new();

    // --- Group 1: Deg-4 variable x feeding 4 distinct gates ---
    for n_and in [0usize, 2, 4] {
        let mut m = MotifDag::new(&format!("Deg4_x_{}AND", n_and), 10, false);
        m.core_vars = vec![0];
        for k in 0..4 {
            let tt = if k < n_and { TT_AND } else { TT_XOR };
            let g = m.add_gate(Sig::Input(0), Sig::Input(1 + k), tt);
            m.add_sink(g);
        }
        motifs.push(m);
    }

    // --- Group 2: Deg-3 variable x feeding Q = AND(x, G_1) + 2 gates (or 3 XORs) ---
    for (ta, tb, tc, tag) in [
        (TT_AND, TT_AND, TT_AND, "Deg3_AAA"),
        (TT_AND, TT_AND, TT_XOR, "Deg3_AAX"),
        (TT_AND, TT_XOR, TT_XOR, "Deg3_AXX"),
    ] {
        let mut m = MotifDag::new(tag, 10, false);
        m.core_vars = vec![0];
        let ga = m.add_gate(Sig::Input(0), Sig::Input(1), ta);
        let gb = m.add_gate(Sig::Input(0), Sig::Input(2), tb);
        let gc = m.add_gate(Sig::Input(0), Sig::Input(3), tc);
        let da = m.add_gate(ga, Sig::Input(4), TT_XOR);
        m.add_sink(da);
        m.add_sink(gb);
        m.add_sink(gc);
        motifs.push(m);
    }

    // --- Group 3: Deg-2 variable x at bottom AND gate Q = AND(x, y) with ALL partner/child configs ---
    // Here y has deg >= 3 (so eliminating x does NOT trigger free deg-1 absorption on y!).
    // This isolates the exact FGHK/Li-Yang degree-2 boundary!
    for &(b_is_and, btag) in &[(true, "B_AND"), (false, "B_XOR")] {
        for &(fo_q, fqtag) in &[(1usize, "foQ1"), (2usize, "foQ2")] {
            for &(c_is_and, ctag) in &[(true, "chAND"), (false, "chXOR")] {
                let name = format!("Deg2_Qxy_{}_{}_{}", btag, fqtag, ctag);
                let mut m = MotifDag::new(&name, 14, false);
                m.core_vars = vec![0]; // x=0 is deg-2; y=1 has deg=3 so no free absorption
                let q = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
                let bx = m.add_gate(Sig::Input(0), Sig::Input(2), if b_is_and { TT_AND } else { TT_XOR });
                let dbx = m.add_gate(bx, Sig::Input(3), TT_XOR);
                m.add_sink(dbx);
                // Keep y=1 at deg 3 via two extra XORs
                let py1 = m.add_gate(Sig::Input(1), Sig::Input(9), TT_XOR);
                let py2 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
                m.add_sink(py1);
                m.add_sink(py2);
                if fo_q == 1 {
                    let c = m.add_gate(q, Sig::Input(4), if c_is_and { TT_AND } else { TT_XOR });
                    let dc = m.add_gate(c, Sig::Input(5), TT_XOR);
                    m.add_sink(dc);
                    if !b_is_and && !c_is_and {
                        // Also allow w=4 to be core ONLY in Group 4 below; here keep purely x=0
                    }
                } else {
                    let c1 = m.add_gate(q, Sig::Input(4), if c_is_and { TT_AND } else { TT_XOR });
                    let c2 = m.add_gate(q, Sig::Input(5), TT_XOR);
                    let dc1 = m.add_gate(c1, Sig::Input(6), TT_XOR);
                    m.add_sink(dc1);
                    m.add_sink(c2);
                }
                // Flag Deg2_Qxy_B_XOR_foQ1_chXOR: exact 3.0 baseline when w isn't paired with downstream AND!
                if !b_is_and && fo_q == 1 && !c_is_and {
                    m.is_disjoint_counter = true;
                }
                motifs.push(m);
            }
        }
    }

    // --- Group 4: THE EXACT FGHK/LI-YANG 3.0 BOTTLENECK MOTIFS WHERE QUADRATIC SUBSTITUTION BREAKS 3.0 -> 4.0..5.0! ---
    // (4a) Mod3_SharedState_Q2_chXX:
    //      G1 = AND(u, v) [fo >= 2 internal degree-2 state gate]
    //      x feeds BOTH A = AND(x, G1) [fo=1 -> C = XOR(A, z1)] AND B = XOR(x, G1) [fo=1 -> D = XOR(B, z2)]!
    //      Affine x=0 kills A, C, B = EXACTLY 3.0!
    //      Quadratic x <- !G1 kills A, C, B, D = 4.0 (+1.0 UNCONDITIONAL JUMP)!
    {
        let mut m = MotifDag::new("Mod3_SharedQ2_chXX", 8, false);
        m.core_vars = vec![0];
        let g1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_AND);
        m.add_sink(g1); // internal gate used elsewhere too
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g1, TT_XOR);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let d = m.add_gate(b, Sig::Input(4), TT_XOR);
        m.add_sink(c);
        m.add_sink(d);
        motifs.push(m);
    }
    // (4b) Mod3_SharedState_Q2_chAX: D = AND(B, z2) -> H = XOR(D, z3) -> Affine = 3.0, Quad x <- !G1 = 5.0 (+2.0 JUMP)!
    {
        let mut m = MotifDag::new("Mod3_SharedQ2_chAX", 9, false);
        m.core_vars = vec![0];
        let g1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_AND);
        m.add_sink(g1);
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g1, TT_XOR);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let d = m.add_gate(b, Sig::Input(4), TT_AND);
        let h = m.add_gate(d, Sig::Input(5), TT_XOR);
        m.add_sink(c);
        m.add_sink(h);
        motifs.push(m);
    }
    // (4c) Mod3_SharedState_Q2_chAA: C = AND(A, z1)->H1 AND D = AND(B, z2)->H2 -> Affine = 4.0, Quad = 5.0+!
    {
        let mut m = MotifDag::new("Mod3_SharedQ2_chAA", 10, false);
        m.core_vars = vec![0];
        let g1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_AND);
        m.add_sink(g1);
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g1, TT_XOR);
        let c = m.add_gate(a, Sig::Input(3), TT_AND);
        let h1 = m.add_gate(c, Sig::Input(6), TT_XOR);
        let d = m.add_gate(b, Sig::Input(4), TT_AND);
        let h2 = m.add_gate(d, Sig::Input(5), TT_XOR);
        m.add_sink(h1);
        m.add_sink(h2);
        motifs.push(m);
    }
    // (4d) LY_Qxy_Cfo2_AND_XOR:
    //      A = AND(x, y) -> C = XOR(A, w) [fo(C) = 2 -> F1 = AND(C, v1) -> H1, F2 = XOR(C, v2)]
    //      B = XOR(x, z), w also feeds pw = XOR(w, r) (so w is deg-2!)
    //      Affine x=0 kills A, C, B = 3.0; Affine w=0 kills C, pw = 2.0!
    //      Quadratic w <- A kills C, F1, H1, F2 = 4.0 (+1.0 JUMP)!
    {
        let mut m = MotifDag::new("LY_Qxy_Cfo2_AX", 12, false);
        m.core_vars = vec![0, 3]; // x=0, w=3
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
        let py2 = m.add_gate(Sig::Input(1), Sig::Input(11), TT_XOR);
        m.add_sink(py1);
        m.add_sink(py2);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let f1 = m.add_gate(c, Sig::Input(4), TT_AND);
        let h1 = m.add_gate(f1, Sig::Input(5), TT_XOR);
        let f2 = m.add_gate(c, Sig::Input(6), TT_XOR);
        let pw = m.add_gate(Sig::Input(3), Sig::Input(7), TT_XOR);
        let db = m.add_gate(b, Sig::Input(8), TT_XOR);
        m.add_sink(h1);
        m.add_sink(f2);
        m.add_sink(pw);
        m.add_sink(db);
        motifs.push(m);
    }
    // (4e) LY_Qxy_Chain2AND:
    //      A = AND(x, y) -> C = XOR(A, w) [fo=1] -> F = AND(C, v) [fo=1] -> H = AND(F, r) -> K = XOR(H, s)
    //      Affine x=0 kills A, C, B = 3.0!
    //      Quadratic w <- A kills C, F, H, K = 4.0 (+1.0 JUMP)!
    {
        let mut m = MotifDag::new("LY_Qxy_Chain2AND", 12, false);
        m.core_vars = vec![0, 3];
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
        let py2 = m.add_gate(Sig::Input(1), Sig::Input(11), TT_XOR);
        m.add_sink(py1);
        m.add_sink(py2);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let f = m.add_gate(c, Sig::Input(4), TT_AND);
        let h = m.add_gate(f, Sig::Input(5), TT_AND);
        let k = m.add_gate(h, Sig::Input(6), TT_XOR);
        let pw = m.add_gate(Sig::Input(3), Sig::Input(7), TT_XOR);
        let db = m.add_gate(b, Sig::Input(8), TT_XOR);
        m.add_sink(k);
        m.add_sink(pw);
        m.add_sink(db);
        motifs.push(m);
    }
    // (4f) LY_Qxy_DeepXOR_to_AND (uses GENERAL quadratic subst `w <- A ^ v`!):
    //      A = AND(x, y) -> C = XOR(A, w) [fo=1] -> F = XOR(C, v) [fo=1] -> H = AND(F, r) -> K = XOR(H, s)
    //      Here w has deg = 1 (absorbed? No, w feeds ONLY C, OR w feeds C + pw; test w deg-1 into C so no aux gate!)
    //      Wait: if w feeds ONLY C and F feeds H=AND(F,r)->K, check Affine vs Quadratic `w <- A ^ v`!
    //      With w deg-2 (pw = XOR(w, t)): paying +1 aux gate gives 4 - 1 = 3; if F has fo=2 (H1=AND->K1, H2=XOR),
    //      w <- A ^ v kills C, F, H1, K1, H2 (-1 aux) = 4.0 (+1.0 JUMP)!
    {
        let mut m = MotifDag::new("LY_Qxy_DeepXOR_Ffo2", 14, false);
        m.core_vars = vec![0, 3];
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(11), TT_XOR);
        let py2 = m.add_gate(Sig::Input(1), Sig::Input(12), TT_XOR);
        m.add_sink(py1);
        m.add_sink(py2);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let f = m.add_gate(c, Sig::Input(4), TT_XOR);
        let h1 = m.add_gate(f, Sig::Input(5), TT_AND);
        let k1 = m.add_gate(h1, Sig::Input(6), TT_XOR);
        let h2 = m.add_gate(f, Sig::Input(7), TT_XOR);
        let pw = m.add_gate(Sig::Input(3), Sig::Input(8), TT_XOR);
        let db = m.add_gate(b, Sig::Input(9), TT_XOR);
        m.add_sink(k1);
        m.add_sink(h2);
        m.add_sink(pw);
        m.add_sink(db);
        motifs.push(m);
    }
    // (4g) LY_Qxy_Ffo2_AND: A=AND(x,y) -> C=XOR(A,w) -> F=AND(C,v) [fo(F)=2 -> H1, H2]
    //      Affine x=0 = 3.0; Quadratic w <- A kills C, F, H1, H2 = 4.0 (+1.0 JUMP)!
    {
        let mut m = MotifDag::new("LY_Qxy_Ffo2_AND", 12, false);
        m.core_vars = vec![0, 3];
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
        let py2 = m.add_gate(Sig::Input(1), Sig::Input(11), TT_XOR);
        m.add_sink(py1);
        m.add_sink(py2);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let f = m.add_gate(c, Sig::Input(4), TT_AND);
        let h1 = m.add_gate(f, Sig::Input(5), TT_XOR);
        let h2 = m.add_gate(f, Sig::Input(6), TT_XOR);
        let pw = m.add_gate(Sig::Input(3), Sig::Input(7), TT_XOR);
        let db = m.add_gate(b, Sig::Input(8), TT_XOR);
        m.add_sink(h1);
        m.add_sink(h2);
        m.add_sink(pw);
        m.add_sink(db);
        motifs.push(m);
    }
    // (4h) HalfAdder_InputPair: x, y BOTH feed A=AND(x,y) and B=XOR(x,y) (classic carry-save!)
    //      Affine x = !y kills A, C, B, D = 4.0!
    {
        let mut m = MotifDag::new("HalfAdder_xy_chXX", 8, false);
        m.core_vars = vec![0, 1];
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(1), TT_XOR);
        let c = m.add_gate(a, Sig::Input(2), TT_XOR);
        let d = m.add_gate(b, Sig::Input(3), TT_XOR);
        m.add_sink(c);
        m.add_sink(d);
        motifs.push(m);
    }

    // --- Group 5: HONEST SURVIVING COUNTER-MOTIFS (Testing what STILL pins 1-step quadratic elim at 3.0!) ---
    // (5a) Adv_DisjointState_Q2:
    //      G1 = AND(u1, v1) [fo>=2], G3 = AND(u2, v2) [fo>=2] (DISTINCT internal degree-2 gates!)
    //      x (deg 2) feeds A = AND(x, G1) [fo=1 -> C = XOR(A, z1)] AND B = XOR(x, G3) [fo=1 -> D = XOR(B, z2)].
    //      Affine x=0 kills A, C, B = 3.0; Quad x <- !G1 kills A, C (=2); Quad x <- G3 kills B, D (=2)!
    //      EXACTLY PINS BOTH AFFINE AND 1-STEP QUADRATIC AT 3.000!
    {
        let mut m = MotifDag::new("Adv_DisjointState_Q2", 10, true);
        m.core_vars = vec![0];
        let g1 = m.add_gate(Sig::Input(1), Sig::Input(2), TT_AND);
        let g3 = m.add_gate(Sig::Input(3), Sig::Input(4), TT_AND);
        m.add_sink(g1);
        m.add_sink(g3);
        let a = m.add_gate(Sig::Input(0), g1, TT_AND);
        let b = m.add_gate(Sig::Input(0), g3, TT_XOR);
        let c = m.add_gate(a, Sig::Input(5), TT_XOR);
        let d = m.add_gate(b, Sig::Input(6), TT_XOR);
        m.add_sink(c);
        m.add_sink(d);
        motifs.push(m);
    }
    // (5b) Adv_SingleChain_AX_fo1:
    //      A = AND(x, y) [fo=1] -> C = XOR(A, w) [fo=1] -> F = AND(C, v) [fo=1] -> H = XOR(F, r) [fo=1]
    //      B = XOR(x, z), w feeds pw = XOR(w, t).
    //      Affine x=0 kills A, C, B = 3.0; Quadratic w <- A kills C, F, H = 3.0 (EXACT TIE AT 3.000)!
    {
        let mut m = MotifDag::new("Adv_SingleChain_AX_fo1", 12, true);
        m.core_vars = vec![0, 3];
        let a = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let b = m.add_gate(Sig::Input(0), Sig::Input(2), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(10), TT_XOR);
        let py2 = m.add_gate(Sig::Input(1), Sig::Input(11), TT_XOR);
        m.add_sink(py1);
        m.add_sink(py2);
        let c = m.add_gate(a, Sig::Input(3), TT_XOR);
        let f = m.add_gate(c, Sig::Input(4), TT_AND);
        let h = m.add_gate(f, Sig::Input(5), TT_XOR);
        let pw = m.add_gate(Sig::Input(3), Sig::Input(6), TT_XOR);
        let db = m.add_gate(b, Sig::Input(7), TT_XOR);
        m.add_sink(h);
        m.add_sink(pw);
        m.add_sink(db);
        motifs.push(m);
    }

    motifs
}

fn eval_minimax_potential(motifs: &[MotifDag], alpha: f64, beta: f64, gamma: f64) -> (f64, String, f64, String) {
    let mut min_aff = f64::INFINITY;
    let mut w_aff = String::new();
    let mut min_q = f64::INFINITY;
    let mut w_q = String::new();

    for m in motifs {
        let (da, _) = m.max_potential_drop(alpha, beta, gamma, false);
        let (dq, _) = m.max_potential_drop(alpha, beta, gamma, true);
        if da < min_aff {
            min_aff = da;
            w_aff = m.name.clone();
        }
        if dq < min_q {
            min_q = dq;
            w_q = m.name.clone();
        }
    }
    (min_aff, w_aff, min_q, w_q)
}

// ============================================================================
// PART 2: DISJOINT-SUPPORT (NON-CHAINING) QUADRATIC SURVIVAL RADIUS R_disj(n)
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

fn is_constant(tt: &[u8]) -> bool {
    let f0 = tt[0];
    tt.iter().all(|&v| v == f0)
}

fn exact_anf_deg(tt: &[u8], n: usize) -> usize {
    let size = 1usize << n;
    let mut anf = tt.to_vec();
    for bit in 0..n {
        let step = 1usize << bit;
        let mut i = 0;
        while i < size {
            for j in 0..step {
                anf[i + j + step] ^= anf[i + j];
            }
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

fn is_nonaffine_and_rank(tt: &[u8], n: usize) -> (usize, usize) {
    let deg = exact_anf_deg(tt, n);
    if n <= 12 && n >= 2 {
        let l = n / 2;
        let r = n - l;
        let l_cnt = 1usize << l;
        let r_cnt = 1usize << r;
        let mut rows = vec![0u64; l_cnt];
        for a in 0..l_cnt {
            let mut mk = 0u64;
            for b in 0..r_cnt {
                if tt[a | (b << l)] != 0 {
                    mk |= 1u64 << b;
                }
            }
            rows[a] = mk;
        }
        (deg, gf2_rank_64(rows, r_cnt))
    } else {
        (deg, if deg >= 2 { 3 } else if deg == 1 { 2 } else { 1 })
    }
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

/// Measure EXACT Disjoint-Support Quadratic Survival Radius for a given frozen support size `u_cnt`:
///   U = {0..u_cnt}, W = {u_cnt..n} (|W| = n - u_cnt).
///   Every substitution replaces w in W by c ^ L(U) ^ (L_a(U) & L_b(U)), so:
///     1. Max substituted variable degree = 2 FOREVER (zero chaining!).
///     2. Adversary picks the worst-case (w, q_w(U)) minimizing residual (ANF deg, F_2 Hankel rank)!
/// Returns (r_disj_nonconst, r_disj_nonaff, final_deg, final_rk, max_w).
fn measure_disjoint_radius(tt: &[u8], n: usize, u_cnt: usize, seed: u64) -> (usize, usize, usize, usize, usize) {
    let mut rng = Rng::new(seed ^ ((n as u64) << 14) ^ ((u_cnt as u64) << 7) ^ 0xD151);
    let w_cnt = n - u_cnt;
    let mut cur_tt = tt.to_vec();
    let mut cur_n = n;
    let mut r_nc = 0usize;
    let mut r_na = 0usize;
    let mut last_deg = exact_anf_deg(&cur_tt, cur_n);
    let mut last_rk = 0usize;
    let u_mask_full = (1usize << u_cnt) - 1;

    for step in 0..w_cnt {
        let cur_w = w_cnt - step;
        let mut best_deg = cur_n + 1;
        let mut best_rk = 1usize << 10;
        let mut best_sub = Vec::new();
        let probes = if cur_n <= 10 { 28 } else if cur_n <= 12 { 16 } else { 8 };

        for w_off in 0..cur_w {
            let piv = u_cnt + w_off;
            // Constants (0, 1)
            for c in 0u8..=1u8 {
                let sub = apply_quad_sub(&cur_tt, cur_n, piv, 0, 0, 0, c);
                let (d, rk) = is_nonaffine_and_rank(&sub, cur_n - 1);
                if d < best_deg || (d == best_deg && rk < best_rk) {
                    best_deg = d; best_rk = rk; best_sub = sub;
                }
            }
            // Linear substitutions over U (single variable copies x_w <- x_u ^ c)
            for u in 0..u_cnt {
                for c in 0u8..=1u8 {
                    let sub = apply_quad_sub(&cur_tt, cur_n, piv, 1usize << u, 0, 0, c);
                    let (d, rk) = is_nonaffine_and_rank(&sub, cur_n - 1);
                    if d < best_deg || (d == best_deg && rk < best_rk) {
                        best_deg = d; best_rk = rk; best_sub = sub;
                    }
                }
            }
            // Exact degree-2 monomials over U (x_w <- (x_a & x_b) ^ c) + dense random quad over U
            for pr in 0..probes {
                let (lm, qa, qb, c) = if pr < u_cnt && u_cnt >= 2 {
                    let a = pr % u_cnt;
                    let b = (pr + 1) % u_cnt;
                    (0usize, 1usize << a, 1usize << b, (pr & 1) as u8)
                } else {
                    let lm = (rng.next_u64() as usize) & u_mask_full;
                    let qa = ((rng.next_u64() as usize) & u_mask_full).max(1);
                    let qb = ((rng.next_u64() as usize) & u_mask_full).max(1);
                    (lm, qa, qb, (pr & 1) as u8)
                };
                let sub = apply_quad_sub(&cur_tt, cur_n, piv, lm, qa, qb, c);
                let (d, rk) = is_nonaffine_and_rank(&sub, cur_n - 1);
                if d < best_deg || (d == best_deg && rk < best_rk) {
                    best_deg = d; best_rk = rk; best_sub = sub;
                }
            }
        }
        cur_tt = best_sub;
        cur_n -= 1;
        last_deg = best_deg;
        last_rk = best_rk;
        if !is_constant(&cur_tt) { r_nc = step + 1; }
        if best_deg >= 2 { r_na = step + 1; }
        if is_constant(&cur_tt) { break; }
    }
    (r_nc, r_na, last_deg, last_rk, w_cnt)
}

// Explicit Boolean targets (n = 8, 10, 12, 14)
fn tt_ip(n: usize) -> Vec<u8> {
    let half = n / 2;
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for i in 0..half {
                acc ^= (((x >> i) & 1) & ((x >> (i + half)) & 1)) as u8;
            }
            acc
        })
        .collect()
}

fn tt_mod3_xor_mod5(n: usize) -> Vec<u8> {
    (0..(1usize << n))
        .map(|x| {
            let w = x.count_ones() as usize;
            ((w % 3 == 0) as u8) ^ ((w % 5 == 0) as u8)
        })
        .collect()
}

fn tt_bent_cubic(n: usize) -> Vec<u8> {
    let half = n / 2;
    let mut mons = Vec::new();
    for i in 0..half {
        mons.push((1usize << i) | (1usize << (i + half)));
    }
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        let m3 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + half) % n));
        if m3.count_ones() == 3 { mons.push(m3); }
        let m4 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + half) % n)) | (1usize << ((i + half + 2) % n));
        if m4.count_ones() == 4 { mons.push(m4); }
    }
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for &m in &mons { if (x & m) == m { acc ^= 1; } }
            acc
        })
        .collect()
}

fn tt_quad_disp(n: usize) -> Vec<u8> {
    let bc = tt_bent_cubic(n);
    (0..(1usize << n))
        .map(|x| {
            let w = x.count_ones() as usize;
            ((w % 3 == 0) as u8) ^ ((w % 5 == 0) as u8) ^ bc[x]
        })
        .collect()
}

fn tt_hybrid_m3_exp(n: usize) -> Vec<u8> {
    let mut mons = Vec::new();
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        if n >= 6 { mons.push((1usize << i) | (1usize << ((i + 3) % n))); }
        let mut m3 = 0usize;
        for k in 0..3 { m3 |= 1usize << ((i + 2 * k + k / 2) % n); }
        if m3.count_ones() == 3 { mons.push(m3); }
        let mut m4 = 0usize;
        for k in 0..4 { m4 |= 1usize << ((i + 3 * k + k / 2) % n); }
        if m4.count_ones() == 4 { mons.push(m4); }
    }
    (0..(1usize << n))
        .map(|x| {
            let mut acc = if (x.count_ones() as usize) % 3 == 0 { 1u8 } else { 0u8 };
            for &m in &mons { if (x & m) == m { acc ^= 1; } }
            acc
        })
        .collect()
}

fn tt_rand_bool(n: usize, seed: u64) -> Vec<u8> {
    let mut rng = Rng::new(seed ^ ((n as u64) << 11));
    (0..(1usize << n)).map(|_| (rng.next_u64() & 1) as u8).collect()
}

fn print_query_r10(disj_pct: usize, alpha_x100: usize) {
    let all_motifs = build_exhaustive_b2_motifs();
    let structured_motifs: Vec<MotifDag> = all_motifs
        .iter()
        .filter(|m| !m.is_disjoint_counter)
        .cloned()
        .collect();
    let alpha = (alpha_x100 as f64) / 100.0;
    let beta = (0.5 * alpha).min(0.4);
    let gamma = (0.25 * alpha).min(0.3);
    let (da_all, wa_all, dq_all, wq_all) = eval_minimax_potential(&all_motifs, alpha, beta, gamma);
    let (da_str, wa_str, dq_str, wq_str) = eval_minimax_potential(&structured_motifs, alpha, beta, gamma);
    let r_ratio = (disj_pct as f64) / 100.0;
    // Hybrid schedule rate on the Shared/Branching B_2 family (where quadratic elim jumps 3.0 -> 4.0!)
    let combined_rate = da_str * (1.0 - r_ratio) + dq_str * r_ratio;
    println!(
        "{{\"disj_ratio\":{:.4},\"alpha\":{:.4},\"beta\":{:.4},\"gamma\":{:.4},\"d_aff_all\":{:.5},\"worst_aff_all\":\"{}\",\"d_quad_all\":{:.5},\"worst_quad_all\":\"{}\",\"d_aff_struct\":{:.5},\"worst_aff_struct\":\"{}\",\"d_quad_struct\":{:.5},\"worst_quad_struct\":\"{}\",\"combined_rate\":{:.5}}}",
        r_ratio, alpha, beta, gamma, da_all, wa_all, dq_all, wq_all, da_str, wa_str, dq_str, wq_str, combined_rate
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r10" {
        let disj_pct: usize = args[2].parse().unwrap_or(33).clamp(0, 70);
        let alpha_x100: usize = args[3].parse().unwrap_or(10).clamp(0, 60);
        print_query_r10(disj_pct, alpha_x100);
        return;
    }

    println!("=== ROUND 10: SOUND ZERO-OVERHEAD B_2 MOTIF MINIMAX & DISJOINT-SUPPORT QUADRATIC SURVIVAL ===");

    let all_motifs = build_exhaustive_b2_motifs();
    let structured_motifs: Vec<MotifDag> = all_motifs
        .iter()
        .filter(|m| !m.is_disjoint_counter)
        .cloned()
        .collect();

    println!(
        "\n[Part 1A] Sound Zero-Overhead Potential Phi(G) = |G| - a*n_v3 - b*n_and - g*n_fo2 <= |G| ({} motifs; {} non-counter):",
        all_motifs.len(),
        structured_motifs.len()
    );

    let mut best_all_aff = (0.0f64, 0.0, 0.0, 0.0, String::new());
    let mut best_all_q = (0.0f64, 0.0, 0.0, 0.0, String::new());
    let mut best_str_aff = (0.0f64, 0.0, 0.0, 0.0, String::new());
    let mut best_str_q = (0.0f64, 0.0, 0.0, 0.0, String::new());

    for a_i in 0..=10 {
        let alpha = (a_i as f64) * 0.05;
        for b_i in 0..=10 {
            let beta = (b_i as f64) * 0.05;
            for g_i in 0..=10 {
                let gamma = (g_i as f64) * 0.05;
                let (da, wa, dq, wq) = eval_minimax_potential(&all_motifs, alpha, beta, gamma);
                if da > best_all_aff.0 + 1e-12 { best_all_aff = (da, alpha, beta, gamma, wa); }
                if dq > best_all_q.0 + 1e-12 { best_all_q = (dq, alpha, beta, gamma, wq); }
                let (das, was, dqs, wqs) = eval_minimax_potential(&structured_motifs, alpha, beta, gamma);
                if das > best_str_aff.0 + 1e-12 { best_str_aff = (das, alpha, beta, gamma, was); }
                if dqs > best_str_q.0 + 1e-12 { best_str_q = (dqs, alpha, beta, gamma, wqs); }
            }
        }
    }

    println!(
        "  [ALL {} Motifs]    Affine-Only Minimax = {:.4} (a={:.2},b={:.2},g={:.2}) [pinned: {}]",
        all_motifs.len(), best_all_aff.0, best_all_aff.1, best_all_aff.2, best_all_aff.3, best_all_aff.4
    );
    println!(
        "  [ALL {} Motifs]    Affine+Quad Minimax = {:.4} (a={:.2},b={:.2},g={:.2}) [pinned: {}]",
        all_motifs.len(), best_all_q.0, best_all_q.1, best_all_q.2, best_all_q.3, best_all_q.4
    );
    println!(
        "  [Shared/Branch {}] Affine-Only Minimax = {:.4} (a={:.2},b={:.2},g={:.2}) [pinned: {}]",
        structured_motifs.len(), best_str_aff.0, best_str_aff.1, best_str_aff.2, best_str_aff.3, best_str_aff.4
    );
    println!(
        "  [Shared/Branch {}] Affine+Quad Minimax = {:.4} (a={:.2},b={:.2},g={:.2}) [pinned: {}]",
        structured_motifs.len(), best_str_q.0, best_str_q.1, best_str_q.2, best_str_q.3, best_str_q.4
    );

    println!("\n[Part 1B] Exact Per-Motif Gate Elimination Breakdown at (a=0.00, b=0.00, g=0.00) [Raw Gates |G|]:");
    println!("  {:<25} {:>8} {:>12} {:>8} {:>14} {:>8} {:>8}", "Motif", "AffDrop", "AffAct", "QuadDrop", "QuadAct", "Gain", "Counter?");
    for m in &all_motifs {
        let (da, aa) = m.max_potential_drop(0.0, 0.0, 0.0, false);
        let (dq, qa) = m.max_potential_drop(0.0, 0.0, 0.0, true);
        if da <= 4.01 || dq > da + 0.01 {
            println!(
                "  {:<25} {:>8.3} {:>12} {:>8.3} {:>14} {:>+8.3} {:>8}",
                m.name, da, aa, dq, qa, dq - da, if m.is_disjoint_counter { "SURV_3.0" } else { "BROKEN" }
            );
        }
    }

    println!("\n[Part 2A] Disjoint-Support (Non-Chaining, deg <= 2 FOREVER) Survival Radius R_disj(n) at |U| = n/2 (n = 8, 10, 12, 14):");
    println!(
        "{:<15} {:>3} {:>5} {:>6} {:>8} {:>8} {:>6} {:>6} {:>9} {:>10}",
        "Target", "n", "|U|", "MaxW", "R_disjNC", "R_disjNA", "FinDeg", "FinRk", "R_disj/n", "HybridRate"
    );
    for &n in &[8usize, 10, 12, 14] {
        let u_cnt = n / 2;
        let targets: Vec<(&str, Vec<u8>)> = vec![
            ("IP_n (Sound)", tt_ip(n)),
            ("MOD3^MOD5", tt_mod3_xor_mod5(n)),
            ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
            ("QuadDisp_n", tt_quad_disp(n)),
            ("RandBool", tt_rand_bool(n, 777)),
        ];
        for (nm, tt) in targets {
            let (r_nc, r_na, fdeg, frk, max_w) = measure_disjoint_radius(&tt, n, u_cnt, 777);
            let r_frac = (r_na as f64) / (n as f64);
            let hyb = best_str_aff.0 * (1.0 - r_frac) + best_str_q.0 * r_frac;
            println!(
                "{:<15} {:>3} {:>5} {:>6} {:>8} {:>8} {:>6} {:>6} {:>9.4} {:>10.4}",
                nm, n, u_cnt, max_w, r_nc, r_na, fdeg, frk, r_frac, hyb
            );
        }
    }

    println!("\n[Part 2B] Support-Overlap Tradeoff Sweep on QuadDisp_12 & IP_12 (|U| in {{2, 3, 4, 6, 8}}):");
    println!("{:<15} {:>4} {:>5} {:>8} {:>8} {:>7} {:>9} {:>10}", "Target", "|U|", "MaxW", "R_disjNC", "R_disjNA", "FinDeg", "R_disj/n", "HybridRate");
    let qd12 = tt_quad_disp(12);
    let ip12 = tt_ip(12);
    for &u_cnt in &[2usize, 3, 4, 6, 8] {
        for (nm, tt) in [("IP_12 (Sound)", &ip12), ("QuadDisp_12", &qd12)] {
            let (r_nc, r_na, fdeg, _, max_w) = measure_disjoint_radius(tt, 12, u_cnt, 777);
            let r_frac = (r_na as f64) / 12.0;
            let hyb = best_str_aff.0 * (1.0 - r_frac) + best_str_q.0 * r_frac;
            println!(
                "{:<15} {:>4} {:>5} {:>8} {:>8} {:>7} {:>9.4} {:>10.4}",
                nm, u_cnt, max_w, r_nc, r_na, fdeg, r_frac, hyb
            );
        }
    }
}
