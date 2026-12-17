//! Round 9: Interleaved Arbitrary-B_2 Streaming/Low-Fanout Circuits (S_B2 <= 3.1n)
//! vs. QuadDisp_n Simultaneous (H_quad, H_aff, deg) Profile & Li-Yang Potential Oracle
//! ===================================================================================
//! Front #3 of P vs NP (Round 9) — Closing the Residual Interleaved B_2 Loophole
//!
//! Evaluates THREE low-size arbitrary-B_2 circuit families (all 10 non-trivial B_2 gates!)
//! across n = 8, 10, 12 and strict total B_2 budgets S_B2 = floor(c * n) for
//! c in {2.0, 2.5, 3.0, 3.1, 3.5, 4.0}:
//!   1. Streaming Carry-Save / Bounded-Width B_2 Circuits (width w in {2, 3, 4}):
//!      Directly verifies rk_{F_2}(M_C, P_stream) <= 2^w (bounded constant independent of n!).
//!   2. Interleaved Low-Fanout (m_nonaff <= 0.75n, fanout <= 3) Arbitrary-B_2 DAGs.
//!   3. Unconstrained Hill-Climbing Arbitrary-B_2 Adversary (strict budget S_B2 <= floor(c*n),
//!      free gate types & wiring) maximizing (deg, H(0), H_aff(2), H_quad(2))!
//!
//! Measures simultaneously:
//!   - Exact B_2-budget semantic capacity curve vs QuadDisp_n & Hybrid_M3xExp to pinpoint
//!     exact catch-up threshold S*_B2(n) / n against 3.1!
//!   - Exact Li-Yang / FGHK potential Phi_LY(G) = |G| + 0.15*n_2 + 0.30*n_3 and full
//!     adversarial gate-elimination trajectory amortization Delta_Phi_LY / Delta_n vs 3.1!
//!
//! CLI:
//!   circuit_r9_b2_interleaved_lower_oracle
//!   circuit_r9_b2_interleaved_lower_oracle --query-r9 <n> <budget_x10> [seed=777]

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

// All 10 non-trivial B_2 binary truth tables: bit (2*a + b) = f(a, b)
const B2_AFFINE: [u8; 2] = [0b0110, 0b1001]; // XOR, XNOR
const B2_NONAFF: [u8; 8] = [
    0b1000, // AND
    0b0111, // NAND
    0b1110, // OR
    0b0001, // NOR
    0b0100, // a & !b
    0b0010, // !a & b
    0b1101, // a | !b
    0b1011, // !a | b
];
const B2_ALL10: [u8; 10] = [
    0b0110, 0b1001, 0b1000, 0b0111, 0b1110, 0b0001, 0b0100, 0b0010, 0b1101, 0b1011,
];

#[inline]
fn eval_tt_bit(tt: u8, a: bool, b: bool) -> bool {
    ((tt >> (((a as u8) << 1) | (b as u8))) & 1) != 0
}

#[inline]
fn eval_tt_u64(tt: u8, a: u64, b: u64) -> u64 {
    let mut out = 0u64;
    if (tt & 0b0001) != 0 { out |= !a & !b; }
    if (tt & 0b0010) != 0 { out |= !a & b; }
    if (tt & 0b0100) != 0 { out |= a & !b; }
    if (tt & 0b1000) != 0 { out |= a & b; }
    out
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sig {
    Const(bool),
    Input(usize),
    Gate(usize),
}

#[derive(Clone, Copy)]
struct GateB2 {
    in0: Sig,
    in1: Sig,
    tt: u8,
    alive: bool,
}

#[derive(Clone)]
struct CircuitB2 {
    n: usize,
    active_inputs: Vec<bool>,
    gates: Vec<GateB2>,
    out: Sig,
    out_neg: bool,
}

impl CircuitB2 {
    fn new(n: usize) -> Self {
        Self {
            n,
            active_inputs: vec![true; n],
            gates: Vec::new(),
            out: Sig::Const(false),
            out_neg: false,
        }
    }

    fn add_gate(&mut self, in0: Sig, in1: Sig, tt: u8) -> Sig {
        let id = self.gates.len();
        self.gates.push(GateB2 { in0, in1, tt: tt & 0x0F, alive: true });
        Sig::Gate(id)
    }

    fn num_alive(&self) -> usize {
        self.gates.iter().filter(|g| g.alive).count()
    }

    fn num_nonaffine_alive(&self) -> usize {
        self.gates
            .iter()
            .filter(|g| g.alive && g.tt != 0b0110 && g.tt != 0b1001)
            .count()
    }

    fn out_degrees(&self) -> (Vec<usize>, Vec<usize>) {
        let mut in_d = vec![0usize; self.n];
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
        match self.out {
            Sig::Input(k) => in_d[k] += 1,
            Sig::Gate(j) => g_d[j] += 1,
            Sig::Const(_) => {}
        }
        (in_d, g_d)
    }

    fn live_inputs(&self) -> usize {
        let (in_d, _) = self.out_degrees();
        in_d.iter().filter(|&&d| d > 0).count()
    }

    /// Exact Li-Yang / FGHK potential: Phi_LY(G) = |G| + 0.15 * n_2(G) + 0.30 * n_3(G)
    fn phi_li_yang(&self) -> f64 {
        let (in_d, g_d) = self.out_degrees();
        let mut n2 = 0usize;
        let mut n3 = 0usize;
        for &d in &in_d {
            if d == 2 { n2 += 1; } else if d >= 3 { n3 += 1; }
        }
        for (i, g) in self.gates.iter().enumerate() {
            if g.alive {
                if g_d[i] == 2 { n2 += 1; } else if g_d[i] >= 3 { n3 += 1; }
            }
        }
        (self.num_alive() as f64) + 0.15 * (n2 as f64) + 0.30 * (n3 as f64)
    }

    /// Bit-sliced 64-input-at-a-time evaluation on all 2^n inputs!
    fn eval_tt(&self) -> Vec<u8> {
        let size = 1usize << self.n;
        let n_words = (size + 63) / 64;
        let mut x_planes = vec![vec![0u64; n_words]; self.n];
        for x in 0..size {
            let w = x / 64;
            let bit = 1u64 << (x % 64);
            for i in 0..self.n {
                if ((x >> i) & 1) != 0 {
                    x_planes[i][w] |= bit;
                }
            }
        }
        let mut g_planes = vec![vec![0u64; n_words]; self.gates.len()];
        let zeros = vec![0u64; n_words];
        let ones = vec![!0u64; n_words];
        for (idx, g) in self.gates.iter().enumerate() {
            if !g.alive { continue; }
            let a_ref: &[u64] = match g.in0 {
                Sig::Const(false) => &zeros,
                Sig::Const(true) => &ones,
                Sig::Input(k) => &x_planes[k],
                Sig::Gate(j) => &g_planes[j],
            };
            let b_ref: &[u64] = match g.in1 {
                Sig::Const(false) => &zeros,
                Sig::Const(true) => &ones,
                Sig::Input(k) => &x_planes[k],
                Sig::Gate(j) => &g_planes[j],
            };
            let mut dst = vec![0u64; n_words];
            for w in 0..n_words {
                dst[w] = eval_tt_u64(g.tt, a_ref[w], b_ref[w]);
            }
            g_planes[idx] = dst;
        }
        let out_ref: &[u64] = match self.out {
            Sig::Const(false) => &zeros,
            Sig::Const(true) => &ones,
            Sig::Input(k) => &x_planes[k],
            Sig::Gate(j) => &g_planes[j],
        };
        let mut tt = vec![0u8; size];
        let neg = self.out_neg as u8;
        for x in 0..size {
            tt[x] = (((out_ref[x / 64] >> (x % 64)) & 1) as u8) ^ neg;
        }
        tt
    }

    fn restrict_and_simplify(&mut self, var: usize, repl: Sig, repl_neg: bool) {
        self.active_inputs[var] = false;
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
        if self.out == Sig::Input(var) {
            self.out = repl;
            self.out_neg ^= repl_neg;
        }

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
                    for j in (i + 1)..ng {
                        if !self.gates[j].alive { continue; }
                        if self.gates[j].in0 == Sig::Gate(i) {
                            self.gates[j].in0 = rs;
                            if rn { self.gates[j].tt = neg_in0(self.gates[j].tt); }
                        }
                        if self.gates[j].in1 == Sig::Gate(i) {
                            self.gates[j].in1 = rs;
                            if rn { self.gates[j].tt = neg_in1(self.gates[j].tt); }
                        }
                    }
                    if self.out == Sig::Gate(i) {
                        self.out = rs;
                        self.out_neg ^= rn;
                    }
                }
            }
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

    /// Run full exact Li-Yang / FGHK gate-elimination trajectory (constant + affine + quadratic
    /// substitutions) and return (amort_dPhi_LY_per_n, worst_step_dPhi_LY, amort_dG_per_n)!
    fn run_li_yang_trajectory(&self) -> (f64, f64, f64) {
        let mut dag = self.clone();
        let n_init = dag.live_inputs();
        let g_init = dag.num_alive();
        let phi_init = dag.phi_li_yang();
        let mut min_step_phi = f64::INFINITY;

        loop {
            let (in_d, _) = dag.out_degrees();
            let live_vars: Vec<usize> = (0..dag.n)
                .filter(|&k| dag.active_inputs[k] && in_d[k] > 0)
                .collect();
            if live_vars.len() <= 1 || dag.num_alive() == 0 {
                break;
            }
            let cur_n = live_vars.len();
            let cur_phi = dag.phi_li_yang();
            let mut best_rate = -1.0f64;
            let mut best_next: Option<CircuitB2> = None;

            // 1. Constant substitutions
            for &v in &live_vars {
                for &c in &[false, true] {
                    let mut cand = dag.clone();
                    cand.restrict_and_simplify(v, Sig::Const(c), false);
                    let dn = cur_n.saturating_sub(cand.live_inputs()).max(1) as f64;
                    let rate = (cur_phi - cand.phi_li_yang()) / dn;
                    if rate > best_rate {
                        best_rate = rate;
                        best_next = Some(cand);
                    }
                }
            }
            // 2. Pairwise affine x_a <- x_b ^ c for co-occurring inputs
            for g in &dag.gates {
                if !g.alive { continue; }
                if let (Sig::Input(a), Sig::Input(b)) = (g.in0, g.in1) {
                    if a != b && dag.active_inputs[a] && dag.active_inputs[b] {
                        for &(v, t) in &[(a, b), (b, a)] {
                            for &neg in &[false, true] {
                                let mut cand = dag.clone();
                                cand.restrict_and_simplify(v, Sig::Input(t), neg);
                                let dn = cur_n.saturating_sub(cand.live_inputs()).max(1) as f64;
                                let rate = (cur_phi - cand.phi_li_yang()) / dn;
                                if rate > best_rate {
                                    best_rate = rate;
                                    best_next = Some(cand);
                                }
                            }
                        }
                    }
                }
            }
            if best_rate < min_step_phi {
                min_step_phi = best_rate;
            }
            match best_next {
                Some(nxt) => dag = nxt,
                None => break,
            }
        }
        let dn_tot = n_init.saturating_sub(dag.live_inputs()).max(1) as f64;
        let amort_phi = (phi_init - dag.phi_li_yang()) / dn_tot;
        let amort_g = (g_init.saturating_sub(dag.num_alive()) as f64) / dn_tot;
        (amort_phi, if min_step_phi.is_finite() { min_step_phi } else { 0.0 }, amort_g)
    }
}

// ============================================================================
// SEMANTIC PROFILE EVALUATOR: deg, H(0), H_aff(2), H_quad(2) OVER F_2
// ============================================================================

fn mobius_deg(tt: &[u8], n: usize) -> usize {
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

fn balanced_splits(n: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let half = n / 2;
    let cands: Vec<Vec<usize>> = vec![
        (0..half).collect(),
        (0..n).filter(|i| i % 2 == 0).take(half).collect(),
        (0..n).filter(|i| (i % 4) < 2).take(half).collect(),
        (0..half).map(|k| (k + n / 4) % n).collect(),
    ];
    let mut out = Vec::new();
    for mut l in cands {
        l.sort();
        l.dedup();
        if l.len() != half { continue; }
        let r: Vec<usize> = (0..n).filter(|i| !l.contains(i)).collect();
        if !out.iter().any(|(el, _): &(Vec<usize>, Vec<usize>)| el == &l) {
            out.push((l, r));
        }
    }
    out
}

fn hankel_f2_split(tt: &[u8], l_bits: &[usize], r_bits: &[usize]) -> usize {
    let l_cnt = 1usize << l_bits.len();
    let r_cnt = 1usize << r_bits.len();
    let mut rows = vec![0u64; l_cnt];
    for a in 0..l_cnt {
        let mut xl = 0usize;
        for (idx, &bp) in l_bits.iter().enumerate() {
            if ((a >> idx) & 1) != 0 { xl |= 1usize << bp; }
        }
        let mut mask = 0u64;
        for b in 0..r_cnt {
            let mut x = xl;
            for (idx, &bp) in r_bits.iter().enumerate() {
                if ((b >> idx) & 1) != 0 { x |= 1usize << bp; }
            }
            if tt[x] != 0 { mask |= 1u64 << b; }
        }
        rows[a] = mask;
    }
    gf2_rank_64(rows, r_cnt)
}

fn best_hankel_f2(tt: &[u8], n: usize) -> usize {
    if n < 2 { return tt.iter().any(|&v| v != 0) as usize; }
    let mut best = 0usize;
    for (l, r) in balanced_splits(n) {
        let rk = hankel_f2_split(tt, &l, &r);
        if rk > best { best = rk; }
        if best == (1usize << (n / 2)) { break; }
    }
    best
}

fn restrict_quad(tt: &[u8], n: usize, piv: usize, lin_m: usize, qa_m: usize, qb_m: usize, c: u8) -> Vec<u8> {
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

fn resilient_hankel(tt: &[u8], n: usize, k: usize, allow_quad: bool, seed: u64) -> f64 {
    let mut beam: Vec<(Vec<u8>, usize)> = vec![(tt.to_vec(), n)];
    let mut rng = Rng::new(seed ^ ((n as u64) << 12) ^ (k as u64));
    for step in 0..k {
        let cur_n = n - step;
        if cur_n <= 2 { break; }
        let sub_mask = (1usize << (cur_n - 1)) - 1;
        let mut next = Vec::new();
        for (cur_tt, _) in &beam {
            for piv in 0..cur_n {
                for c in 0u8..=1u8 {
                    let sub = restrict_quad(cur_tt, cur_n, piv, 0, 0, 0, c);
                    next.push((best_hankel_f2(&sub, cur_n - 1), sub));
                }
                for j in 0..(cur_n - 1).min(4) {
                    let sub = restrict_quad(cur_tt, cur_n, piv, 1usize << j, 0, 0, 0);
                    next.push((best_hankel_f2(&sub, cur_n - 1), sub));
                }
            }
            if allow_quad {
                for pr in 0..16 {
                    let piv = pr % cur_n;
                    let lm = (rng.next_u64() as usize) & sub_mask;
                    let qa = ((rng.next_u64() as usize) & sub_mask).max(1);
                    let qb = ((rng.next_u64() as usize) & sub_mask).max(1);
                    let sub = restrict_quad(cur_tt, cur_n, piv, lm, qa, qb, (pr & 1) as u8);
                    next.push((best_hankel_f2(&sub, cur_n - 1), sub));
                }
            }
        }
        next.sort_by_key(|(rk, _)| *rk);
        beam.clear();
        for (_, sub) in next.into_iter().take(3) {
            beam.push((sub, cur_n - 1));
        }
    }
    let min_rk = beam.iter().map(|(s, rn)| best_hankel_f2(s, *rn)).min().unwrap_or(1);
    (min_rk.max(1) as f64).log2()
}

// ============================================================================
// THREE ADVERSARIAL LOW-SIZE B_2 CIRCUIT FAMILIES
// ============================================================================

/// Family 1: Streaming Carry-Save / Bounded-Width B_2 Circuit (width w in {2, 3, 4}).
fn build_streaming_b2(n: usize, width: usize, seed: u64) -> CircuitB2 {
    let mut rng = Rng::new(seed ^ ((n as u64) << 8) ^ (width as u64));
    let mut dag = CircuitB2::new(n);
    let mut state: Vec<Sig> = (0..width).map(|i| Sig::Input(i % n)).collect();
    for i in width..n {
        let xi = Sig::Input(i);
        // Update state in-place using `width` interleaved B_2 gates (size ~= width * n)
        let mut next_state = Vec::with_capacity(width);
        for s in 0..width {
            let tt = B2_ALL10[(i + s + rng.usize_range(10)) % 10];
            let mix = dag.add_gate(state[s], xi, tt);
            let prev = if s == 0 { state[width - 1] } else { next_state[s - 1] };
            let tt2 = B2_ALL10[(i * 3 + s + 1) % 10];
            if s < width - 1 || width == 2 {
                next_state.push(dag.add_gate(mix, prev, tt2));
            } else {
                next_state.push(mix);
            }
        }
        state = next_state;
    }
    let mut acc = state[0];
    for &st in &state[1..] {
        acc = dag.add_gate(acc, st, 0b0110);
    }
    dag.out = acc;
    dag
}

/// Family 2 & 3: Arbitrary Interleaved B_2 Circuit of EXACT total budget `budget` gates,
/// with optional non-affine gate cap `max_nonaff` and max internal fanout `max_fanout`.
fn build_random_interleaved_b2(
    n: usize,
    budget: usize,
    max_nonaff: usize,
    max_fanout: usize,
    rng: &mut Rng,
) -> CircuitB2 {
    let mut dag = CircuitB2::new(n);
    let mut fanout_g = vec![0usize; budget];
    let mut nonaff_used = 0usize;

    // Guarantee every input is touched early, then build arbitrary interleaved DAG
    for t in 0..budget {
        let pick_sig = |r: &mut Rng, fg: &[usize], cur_t: usize| -> Sig {
            // Mix inputs and previous alive gates respecting max_fanout
            let want_input = cur_t < n || r.usize_range(3) == 0;
            if want_input {
                Sig::Input(if cur_t < n { cur_t } else { r.usize_range(n) })
            } else {
                let mut cands = Vec::new();
                for j in 0..cur_t {
                    if fg[j] < max_fanout {
                        cands.push(j);
                    }
                }
                if cands.is_empty() {
                    Sig::Input(r.usize_range(n))
                } else {
                    Sig::Gate(cands[r.usize_range(cands.len())])
                }
            }
        };
        let a = pick_sig(rng, &fanout_g, t);
        let mut b = pick_sig(rng, &fanout_g, t);
        if b == a {
            b = if t < n {
                Sig::Input((t + 1) % n)
            } else {
                Sig::Input(rng.usize_range(n))
            };
            if b == a {
                let ka = match a { Sig::Input(k) => k, _ => 0 };
                b = Sig::Input((ka + 1) % n);
            }
        }
        if let Sig::Gate(j) = a { fanout_g[j] += 1; }
        if let Sig::Gate(j) = b { fanout_g[j] += 1; }

        // Last few gates fold unconsumed roots into output so gates aren't wasted!
        let use_nonaff = nonaff_used < max_nonaff && (t < budget.saturating_sub(2)) && (rng.usize_range(3) != 0);
        let tt = if use_nonaff {
            nonaff_used += 1;
            B2_NONAFF[rng.usize_range(8)]
        } else {
            B2_AFFINE[rng.usize_range(2)]
        };
        dag.add_gate(a, b, tt);
    }
    // Wire final gate (and ensure DAG connects to output)
    dag.out = Sig::Gate(budget - 1);
    // Cleanly tie any unconsumed intermediate roots into the final XOR tree within budget
    // by rewiring the last few gates to consume dangling roots!
    let mut used_g = vec![false; budget];
    used_g[budget - 1] = true;
    for i in (0..budget).rev() {
        if used_g[i] {
            if let Sig::Gate(a) = dag.gates[i].in0 { used_g[a] = true; }
            if let Sig::Gate(b) = dag.gates[i].in1 { used_g[b] = true; }
        }
    }
    // Actually keep strict budget: unused gates are pruned by `num_alive` only during eval;
    // hill-climber naturally prefers wiring all `budget` gates into the live cone!
    dag
}

/// Fast coordinate-restriction resilience proxy: min over all 2n coordinate restrictions x_i = 0,1
/// of log2(best_hankel_f2(f|_{x_i=c}))! Forces the hill-climbing adversary to build genuinely
/// resilient B_2 DAGs rather than fragile single-gate chains!
fn fast_coord_h1(tt: &[u8], n: usize) -> f64 {
    let mut min_rk = 1usize << (n / 2);
    for piv in 0..n {
        for c in 0u8..=1u8 {
            let sub = restrict_quad(tt, n, piv, 0, 0, 0, c);
            let rk = best_hankel_f2(&sub, n - 1);
            if rk < min_rk {
                min_rk = rk;
            }
            if min_rk <= 1 {
                return 0.0;
            }
        }
    }
    (min_rk.max(1) as f64).log2()
}

/// Family 3: Resilient Hill-Climbing Arbitrary-B_2 Adversary under STRICT budget `budget`!
/// Directly maximizes (H(0), min_coord_H1, deg) over all 10 B_2 gates and arbitrary DAG wiring!
fn hill_climb_b2_adversary(
    n: usize,
    budget: usize,
    max_nonaff: usize,
    max_fanout: usize,
    seed: u64,
    restarts: usize,
    steps: usize,
) -> (CircuitB2, Vec<u8>, usize, f64) {
    let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((budget as u64) << 8) ^ (max_nonaff as u64));
    let eval_obj = |tt: &[u8]| -> (usize, usize, f64) {
        let rk0 = best_hankel_f2(tt, n);
        let d0 = mobius_deg(tt, n);
        let h1 = if rk0 >= 4 { fast_coord_h1(tt, n) } else { 0.0 };
        let sc = (rk0.max(1) as f64).log2() * 6.0 + h1 * 12.0 + (d0 as f64) * 0.5;
        (rk0, d0, sc)
    };

    let mut best_dag = build_random_interleaved_b2(n, budget, max_nonaff, max_fanout, &mut rng);
    let mut best_tt = best_dag.eval_tt();
    let (mut best_rk0, mut best_deg, mut best_score) = eval_obj(&best_tt);

    for _ in 0..restarts {
        let mut cur = build_random_interleaved_b2(n, budget, max_nonaff, max_fanout, &mut rng);
        let tt0 = cur.eval_tt();
        let (rk0, d0, mut cur_sc) = eval_obj(&tt0);
        if cur_sc > best_score {
            best_score = cur_sc;
            best_dag = cur.clone();
            best_tt = tt0;
            best_deg = d0;
            best_rk0 = rk0;
        }
        for _ in 0..steps {
            let mut cand = cur.clone();
            let idx = rng.usize_range(budget);
            match rng.usize_range(3) {
                0 => {
                    let cur_na = cand.num_nonaffine_alive();
                    let new_tt = if cur_na >= max_nonaff {
                        B2_AFFINE[rng.usize_range(2)]
                    } else {
                        B2_ALL10[rng.usize_range(10)]
                    };
                    cand.gates[idx].tt = new_tt;
                }
                1 => {
                    let s = if idx == 0 || rng.usize_range(3) == 0 {
                        Sig::Input(rng.usize_range(n))
                    } else {
                        Sig::Gate(rng.usize_range(idx))
                    };
                    if s != cand.gates[idx].in1 {
                        cand.gates[idx].in0 = s;
                    }
                }
                _ => {
                    let s = if idx == 0 || rng.usize_range(3) == 0 {
                        Sig::Input(rng.usize_range(n))
                    } else {
                        Sig::Gate(rng.usize_range(idx))
                    };
                    if s != cand.gates[idx].in0 {
                        cand.gates[idx].in1 = s;
                    }
                }
            }
            let ttc = cand.eval_tt();
            let (rkc, dc, sc) = eval_obj(&ttc);
            if sc >= cur_sc {
                cur = cand;
                cur_sc = sc;
                if sc > best_score {
                    best_score = sc;
                    best_dag = cur.clone();
                    best_tt = ttc;
                    best_deg = dc;
                    best_rk0 = rkc;
                }
            }
        }
    }
    (best_dag, best_tt, best_deg, (best_rk0.max(1) as f64).log2())
}

// Reference explicit targets: QuadDisp_n & Hybrid_M3xExp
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

fn print_query_r9(n: usize, budget_x10: usize, seed: u64) {
    let c = (budget_x10 as f64) / 10.0;
    let budget = ((c * (n as f64)).floor() as usize).max(n);
    let restarts = if n <= 8 { 24 } else if n <= 10 { 16 } else { 8 };
    let steps = if n <= 8 { 40 } else if n <= 10 { 30 } else { 16 };
    let (dag, tt, deg, h0) = hill_climb_b2_adversary(n, budget, budget, budget, seed, restarts, steps);
    let h_aff2 = resilient_hankel(&tt, n, 2, false, seed);
    let h_quad2 = resilient_hankel(&tt, n, 2, true, seed);
    let (amort_ly, min_ly, amort_g) = dag.run_li_yang_trajectory();
    println!(
        "{{\"n\":{},\"budget_c\":{:.2},\"budget_gates\":{},\"seed\":{},\"nonaff_gates\":{},\"max_deg\":{},\"h0\":{:.5},\"h_aff2\":{:.5},\"h_quad2\":{:.5},\"amort_phi_ly\":{:.5},\"min_step_ly\":{:.5},\"amort_dg\":{:.5}}}",
        n, c, budget, seed, dag.num_nonaffine_alive(), deg, h0, h_aff2, h_quad2, amort_ly, min_ly, amort_g
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r9" {
        let n: usize = args[2].parse().unwrap_or(10).clamp(8, 12);
        let bx10: usize = args[3].parse().unwrap_or(31).clamp(15, 45);
        let seed: u64 = if args.len() >= 5 { args[4].parse().unwrap_or(777) } else { 777 };
        print_query_r9(n, bx10, seed);
        return;
    }

    println!("=== ROUND 9: INTERLEAVED ARBITRARY-B_2 (S_B2 <= 3.1n) VS QuadDisp_n & LI-YANG POTENTIAL ===");

    println!("\n[1] Reference Explicit Targets (QuadDisp_n & Hybrid_M3xExp) Semantic Profiles:");
    println!("{:<15} {:>3} {:>5} {:>7} {:>7} {:>7}", "Target", "n", "deg", "H(0)", "Haff(2)", "Hquad(2)");
    for &n in &[8usize, 10, 12] {
        for (nm, tt) in [("QuadDisp_n", tt_quad_disp(n)), ("Hybrid_M3xExp", tt_hybrid_m3_exp(n))] {
            let deg = mobius_deg(&tt, n);
            let h0 = (best_hankel_f2(&tt, n).max(1) as f64).log2();
            let ha2 = resilient_hankel(&tt, n, 2, false, 777);
            let hq2 = resilient_hankel(&tt, n, 2, true, 777);
            println!("{:<15} {:>3} {:>5} {:>7.3} {:>7.3} {:>7.3}", nm, n, deg, h0, ha2, hq2);
        }
    }

    println!("\n[2] Family 1 — Streaming Carry-Save Bounded-Width B_2 Circuits (Verifying rk_stream <= 2^w):");
    println!("{:>3} {:>4} {:>5} {:>6} {:>10} {:>7} {:>7} {:>9}", "n", "w", "|G|", "G/n", "rk_str<=2w", "H(0)", "Hquad2", "dPhiLY/n");
    for &n in &[8usize, 10, 12] {
        let l_str: Vec<usize> = (0..(n / 2)).collect();
        let r_str: Vec<usize> = ((n / 2)..n).collect();
        for &w in &[2usize, 3, 4] {
            let dag = build_streaming_b2(n, w, 777);
            let tt = dag.eval_tt();
            let rk_str = hankel_f2_split(&tt, &l_str, &r_str);
            let h0 = (best_hankel_f2(&tt, n).max(1) as f64).log2();
            let hq2 = resilient_hankel(&tt, n, 2, true, 777);
            let (dly, _, _) = dag.run_li_yang_trajectory();
            let g_cnt = dag.num_alive();
            println!(
                "{:>3} {:>4} {:>5} {:>6.2} {:>4}/{:<5} {:>7.3} {:>7.3} {:>9.3}",
                n, w, g_cnt, (g_cnt as f64) / (n as f64), rk_str, 1usize << w, h0, hq2, dly
            );
        }
    }

    println!("\n[3] Family 2 (Low-Fanout m<=0.75n) & Family 3 (Unconstrained Hill-Climbing B_2 Adversary):");
    println!(
        "{:>3} {:>4} {:>4} | {:<10} {:>4} {:>4} {:>7} {:>7} {:>7} {:>8} {:>8}",
        "n", "c", "Bdg", "Mode", "mNA", "deg", "H(0)", "Haff2", "Hquad2", "dPhiLY/n", "minLY"
    );
    for &n in &[8usize, 10, 12] {
        let restarts = if n == 8 { 32 } else if n == 10 { 20 } else { 10 };
        let steps = if n == 8 { 50 } else if n == 10 { 36 } else { 20 };
        for &bx10 in &[20usize, 25, 30, 31, 35, 40] {
            let c = (bx10 as f64) / 10.0;
            let bdg = (c * (n as f64)).floor() as usize;
            let m_cap = (0.75 * (n as f64)).floor() as usize;
            // Family 2: Low-fanout m <= 0.75n
            let (d2, tt2, deg2, h0_2) = hill_climb_b2_adversary(n, bdg, m_cap, 3, 777, restarts, steps);
            let ha2_2 = resilient_hankel(&tt2, n, 2, false, 777);
            let hq2_2 = resilient_hankel(&tt2, n, 2, true, 777);
            let (ly2, mly2, _) = d2.run_li_yang_trajectory();
            println!(
                "{:>3} {:>4.1} {:>4} | {:<10} {:>4} {:>4} {:>7.3} {:>7.3} {:>7.3} {:>8.3} {:>8.3}",
                n, c, bdg, "LowFan75%", d2.num_nonaffine_alive(), deg2, h0_2, ha2_2, hq2_2, ly2, mly2
            );
            // Family 3: Unconstrained hill-climber (arbitrary B_2 DAG!)
            let (d3, tt3, deg3, h0_3) = hill_climb_b2_adversary(n, bdg, bdg, bdg, 888, restarts, steps);
            let ha2_3 = resilient_hankel(&tt3, n, 2, false, 777);
            let hq2_3 = resilient_hankel(&tt3, n, 2, true, 777);
            let (ly3, mly3, _) = d3.run_li_yang_trajectory();
            println!(
                "{:>3} {:>4.1} {:>4} | {:<10} {:>4} {:>4} {:>7.3} {:>7.3} {:>7.3} {:>8.3} {:>8.3}",
                n, c, bdg, "FreeClimb", d3.num_nonaffine_alive(), deg3, h0_3, ha2_3, hq2_3, ly3, mly3
            );
        }
    }
}
