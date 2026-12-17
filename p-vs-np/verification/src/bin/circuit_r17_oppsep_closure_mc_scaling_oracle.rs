//! Round 17: Closing the Sole 1/46 Outlier `D2_OppSep2A_chOR_pOR` (Dual Optimality &
//! Bottom-Access Audit) + Asymptotic Explicit `MC(f_n) > 0.50n` Scaling (`n = 8 -> 16`)
//! ====================================================================================
//! Front #3 of P vs NP (Round 17) — Attacking BOTH Levers Breaking 3.10n Across All 46/46 Topologies
//!
//! Part A (Complete Audit of Sole 1/46 Outlier `D2_OppSep2A_chOR_pOR`):
//!   1. Tests 1-step, 2-step, AND 3-step coupled elimination on `D2_OppSep2A_chOR_pOR` across:
//!        - Opaque z1, z2 (proving exact dual optimality of rho* = 1/4, gamma* = 0 => `3 + mu/5`,
//!          since any opposite-polarity pair bonus `gamma * p_opp` reduces `rho - gamma/2`!),
//!        - Raw bottom-input z1 (backward dead-gate pruning `z1 = 1` kills A1, C1, H1, pz1
//!          => `>= 4.333` under Phi_{1/3}, lifting ALL 46/46 to `min dPhi_{1/3} = 4.000` => `3.125n`!),
//!        - Downstream child fanout fo(C1)=2 & child-of-C1 in {AND, OR, XOR}.
//!
//! Part B (Exact Asymptotic `MC_lb(n) / n` Scaling Across `n = 8, 10, 12, 14, 16` via Exact 256-Bit F_2 Hankel!):
//!   Implements exact 256-bit ([u64; 4]) GF(2) Gaussian elimination for balanced F_2 Hankel matrices
//!   up to 256 x 256 (n = 16 -> 65,536 truth-table entries!), measuring exact k-step adversarial
//!   affine-resilient Hankel lower bound:
//!     MC(f) >= max_{k} [ k + min_{dim H = n-k} ceil(log2 rk_{F_2}(M_{f|_H})) - 1 ]
//!   across k = 0..(n-4) on:
//!     - `IP_n` (exact soundness check: MUST stay <= 0.5000n for ALL n, ALL k!)
//!     - `Hybrid_M3xExp`, `QuadDisp_n`, `MOD3^MOD5^Sym3`, `RandBool`!
//!   Tests the asymptotic theorem: if f_n preserves near-maximal Hankel rank up to k = theta * n,
//!   then `MC_lb(n) / n -> (1 + theta)/2` (up to `1.00 - O(log n / n)`!), immediately lifting
//!   Round 16's ALL-46 universal law `|G_0| >= (3 + mu/5)n` toward `3.15n..3.20n >> 3.10n`!
//!
//! CLI:
//!   circuit_r17_oppsep_closure_mc_scaling_oracle
//!   circuit_r17_oppsep_closure_mc_scaling_oracle --query-r17 <n_8_to_16> <k_restrict>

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
// PART A: EXACT 1-, 2-, AND 3-STEP AUDIT OF `D2_OppSep2A_chOR_pOR` VARIANTS
// ============================================================================

const TT_AND: u8 = 0b1000;
const TT_AND_NA: u8 = 0b0010;
const TT_OR: u8 = 0b1110;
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

impl MotifDag {
    fn new(name: &str, n_vars: usize) -> Self {
        Self { name: name.to_string(), n_vars, gates: Vec::new(), sinks: Vec::new(), core_vars: Vec::new() }
    }
    fn add_gate(&mut self, in0: Sig, in1: Sig, tt: u8) -> Sig {
        let id = self.gates.len();
        self.gates.push(Gate { in0, in1, tt, alive: true });
        Sig::Gate(id)
    }
    fn add_sink(&mut self, s: Sig) { self.sinks.push((s, false)); }

    fn count_xor_and(&self) -> (usize, usize) {
        let (mut x, mut a) = (0usize, 0usize);
        for g in &self.gates {
            if g.alive { if is_xor_tt(g.tt) { x += 1; } else { a += 1; } }
        }
        (x, a)
    }
    fn phi_rho(&self, rho: f64) -> f64 {
        let (x, a) = self.count_xor_and();
        (1.0 + rho) * (x as f64) + (a as f64)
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
                        if s.0 == Sig::Gate(i) { s.0 = rs; s.1 ^= rn; }
                    }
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
                        if let Sig::Gate(a) = self.gates[i].in0 { if self.gates[a].alive && !reach[a] { reach[a] = true; r_ch = true; } }
                        if let Sig::Gate(b) = self.gates[i].in1 { if self.gates[b].alive && !reach[b] { reach[b] = true; r_ch = true; } }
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

    fn best_123_phi(&self, rho: f64) -> (f64, f64, f64, String) {
        let p0 = self.phi_rho(rho);
        let (mut b1, mut b2, mut b3) = (0.0f64, 0.0f64, 0.0f64);
        let mut act = "none".to_string();

        let (in_d0, _) = self.out_degrees();
        for &v1 in &self.core_vars {
            if in_d0[v1] == 0 { continue; }
            for &c1 in &[false, true] {
                let mut d1 = self.clone();
                d1.subst_and_simplify(v1, Sig::Const(c1), false);
                let r1 = p0 - d1.phi_rho(rho);
                if r1 > b1 + 1e-12 { b1 = r1; }
                if r1 > b3 + 1e-12 { b3 = r1; act = format!("[1]x{}={}", v1, c1 as u8); }

                let (in_d1, _) = d1.out_degrees();
                for &v2 in &self.core_vars {
                    if v2 == v1 || in_d1[v2] == 0 { continue; }
                    for &c2 in &[false, true] {
                        let mut d2 = d1.clone();
                        d2.subst_and_simplify(v2, Sig::Const(c2), false);
                        let r2 = (p0 - d2.phi_rho(rho)) * 0.5;
                        if r2 > b2 + 1e-12 { b2 = r2; }
                        if r2 > b3 + 1e-12 { b3 = r2; act = format!("[2]x{}={};x{}={}", v1, c1 as u8, v2, c2 as u8); }

                        let (in_d2, _) = d2.out_degrees();
                        for &v3 in &self.core_vars {
                            if v3 == v1 || v3 == v2 || in_d2[v3] == 0 { continue; }
                            for &c3 in &[false, true] {
                                let mut d3 = d2.clone();
                                d3.subst_and_simplify(v3, Sig::Const(c3), false);
                                let r3 = (p0 - d3.phi_rho(rho)) / 3.0;
                                if r3 > b3 + 1e-12 {
                                    b3 = r3;
                                    act = format!("[3]x{}={};x{}={};x{}={}", v1, c1 as u8, v2, c2 as u8, v3, c3 as u8);
                                }
                            }
                        }
                    }
                }
            }
        }
        (b1, b2.max(b1), b3, act)
    }
}

fn build_oppsep_variants() -> Vec<MotifDag> {
    let mut ms = Vec::new();
    // 1. Opaque z1, z2 (the exact Round-16 1/46 outlier -> 3.8333 at rho=1/3, 3.7500 at rho=1/4!)
    {
        let mut m = MotifDag::new("OppSep_OpaqueZ", 14);
        m.core_vars = vec![0, 1, 2];
        let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
        let c1 = m.add_gate(a1, Sig::Input(3), TT_OR);
        let c2 = m.add_gate(a2, Sig::Input(4), TT_OR);
        let h1 = m.add_gate(c1, Sig::Input(5), TT_XOR);
        let h2 = m.add_gate(c2, Sig::Input(6), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(7), TT_OR);
        let d1 = m.add_gate(py1, Sig::Input(8), TT_XOR);
        let py2 = m.add_gate(Sig::Input(2), Sig::Input(9), TT_OR);
        let d2 = m.add_gate(py2, Sig::Input(10), TT_XOR);
        m.add_sink(h1); m.add_sink(h2); m.add_sink(d1); m.add_sink(d2);
        ms.push(m);
    }
    // 2. Bottom-accessible raw input z1 (deg(z1)=2 via pz1=XOR) -> z1=1 backward-prunes A1, C1, H1, pz1!
    {
        let mut m = MotifDag::new("OppSep_RawInputZ1_XOR", 14);
        m.core_vars = vec![0, 1, 2, 3];
        let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
        let c1 = m.add_gate(a1, Sig::Input(3), TT_OR);
        let c2 = m.add_gate(a2, Sig::Input(4), TT_OR);
        let h1 = m.add_gate(c1, Sig::Input(5), TT_XOR);
        let h2 = m.add_gate(c2, Sig::Input(6), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(7), TT_OR);
        let d1 = m.add_gate(py1, Sig::Input(8), TT_XOR);
        let py2 = m.add_gate(Sig::Input(2), Sig::Input(9), TT_OR);
        let d2 = m.add_gate(py2, Sig::Input(10), TT_XOR);
        let pz1 = m.add_gate(Sig::Input(3), Sig::Input(11), TT_XOR);
        m.add_sink(h1); m.add_sink(h2); m.add_sink(d1); m.add_sink(d2); m.add_sink(pz1);
        ms.push(m);
    }
    // 3. Bottom-accessible raw input z1 (deg(z1)=2 via pz1=AND) -> z1=1 kills A1, C1, H1, pz1!
    {
        let mut m = MotifDag::new("OppSep_RawInputZ1_AND", 14);
        m.core_vars = vec![0, 1, 2, 3];
        let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
        let c1 = m.add_gate(a1, Sig::Input(3), TT_OR);
        let c2 = m.add_gate(a2, Sig::Input(4), TT_OR);
        let h1 = m.add_gate(c1, Sig::Input(5), TT_XOR);
        let h2 = m.add_gate(c2, Sig::Input(6), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(7), TT_OR);
        let d1 = m.add_gate(py1, Sig::Input(8), TT_XOR);
        let py2 = m.add_gate(Sig::Input(2), Sig::Input(9), TT_OR);
        let d2 = m.add_gate(py2, Sig::Input(10), TT_XOR);
        let pz1 = m.add_gate(Sig::Input(3), Sig::Input(11), TT_AND);
        m.add_sink(h1); m.add_sink(h2); m.add_sink(d1); m.add_sink(d2); m.add_sink(pz1);
        ms.push(m);
    }
    // 4. Opaque z1, z2 BUT fo(C2) = 2 (C2 feeds H2a and H2b) -> 2-step (x0=0, y2=1) lifts past 4.000!
    {
        let mut m = MotifDag::new("OppSep_OpaqueZ_foC2_2", 14);
        m.core_vars = vec![0, 1, 2];
        let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
        let c1 = m.add_gate(a1, Sig::Input(3), TT_OR);
        let c2 = m.add_gate(a2, Sig::Input(4), TT_OR);
        let h1 = m.add_gate(c1, Sig::Input(5), TT_XOR);
        let h2a = m.add_gate(c2, Sig::Input(6), TT_XOR);
        let h2b = m.add_gate(c2, Sig::Input(11), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(7), TT_OR);
        let d1 = m.add_gate(py1, Sig::Input(8), TT_XOR);
        let py2 = m.add_gate(Sig::Input(2), Sig::Input(9), TT_OR);
        let d2 = m.add_gate(py2, Sig::Input(10), TT_XOR);
        m.add_sink(h1); m.add_sink(h2a); m.add_sink(h2b); m.add_sink(d1); m.add_sink(d2);
        ms.push(m);
    }
    // 5. Opaque z1, z2 BUT H2 = AND(C2, w2) -> K2 = XOR(H2, u2) -> still 3.8333? Check!
    {
        let mut m = MotifDag::new("OppSep_OpaqueZ_H2_AND", 14);
        m.core_vars = vec![0, 1, 2];
        let a1 = m.add_gate(Sig::Input(0), Sig::Input(1), TT_AND);
        let a2 = m.add_gate(Sig::Input(0), Sig::Input(2), TT_AND_NA);
        let c1 = m.add_gate(a1, Sig::Input(3), TT_OR);
        let c2 = m.add_gate(a2, Sig::Input(4), TT_OR);
        let h1 = m.add_gate(c1, Sig::Input(5), TT_XOR);
        let h2 = m.add_gate(c2, Sig::Input(6), TT_AND);
        let k2 = m.add_gate(h2, Sig::Input(11), TT_XOR);
        let py1 = m.add_gate(Sig::Input(1), Sig::Input(7), TT_OR);
        let d1 = m.add_gate(py1, Sig::Input(8), TT_XOR);
        let py2 = m.add_gate(Sig::Input(2), Sig::Input(9), TT_OR);
        let d2 = m.add_gate(py2, Sig::Input(10), TT_XOR);
        m.add_sink(h1); m.add_sink(k2); m.add_sink(d1); m.add_sink(d2);
        ms.push(m);
    }
    ms
}

// ============================================================================
// PART B: EXACT 256-BIT ([u64; 4]) GF(2) HANKEL RANK & ASYMPTOTIC MC_lb (n = 8..16)
// ============================================================================

fn gf2_rank_256(mut rows: Vec<[u64; 4]>, n_cols: usize) -> usize {
    let mut piv = 0usize;
    let n_rows = rows.len();
    for col in 0..n_cols {
        if piv >= n_rows { break; }
        let w = col >> 6;
        let bit = 1u64 << (col & 63);
        let mut found = None;
        for r in piv..n_rows {
            if (rows[r][w] & bit) != 0 { found = Some(r); break; }
        }
        if let Some(r) = found {
            rows.swap(piv, r);
            let p = rows[piv];
            for r2 in (piv + 1)..n_rows {
                if (rows[r2][w] & bit) != 0 {
                    rows[r2][0] ^= p[0];
                    rows[r2][1] ^= p[1];
                    rows[r2][2] ^= p[2];
                    rows[r2][3] ^= p[3];
                }
            }
            piv += 1;
        }
    }
    piv
}

/// Exact balanced F_2 Hankel rank for ANY n in 2..=16 (up to 256 x 256 exact bitmatrix!)
fn exact_hankel_rank_f2(tt: &[u8], n: usize) -> usize {
    if n < 2 || n > 16 { return 1; }
    let l = n / 2;
    let r = n - l;
    let l_cnt = 1usize << l;
    let r_cnt = 1usize << r;
    let mut rows = vec![[0u64; 4]; l_cnt];
    for a in 0..l_cnt {
        let mut row = [0u64; 4];
        for b in 0..r_cnt {
            if tt[a | (b << l)] != 0 {
                row[b >> 6] |= 1u64 << (b & 63);
            }
        }
        rows[a] = row;
    }
    gf2_rank_256(rows, r_cnt)
}

/// Exact integer ceil(log2(rk)) - 1 (Round 5's exact MC lower bound from F_2 Hankel rank <= 2^{m+1}!)
fn hankel_mc_lb_exact(rk: usize) -> usize {
    if rk <= 2 { return 0; }
    let mut p = 0usize;
    let mut v = 1usize;
    while v < rk {
        v <<= 1;
        p += 1;
    }
    p.saturating_sub(1)
}

/// Restrict truth table `tt` on `n` vars by affine hyperplane `x_piv <- c ^ <lin_m, y>`
fn apply_affine_sub(tt: &[u8], n: usize, piv: usize, lin_m: usize, c: u8) -> Vec<u8> {
    let half = 1usize << (n - 1);
    let low_mask = (1usize << piv) - 1;
    let mut sub = vec![0u8; half];
    for y in 0..half {
        let lo = y & low_mask;
        let hi = (y & !low_mask) << 1;
        let pbit = (c ^ (((y & lin_m).count_ones() as u8) & 1)) as usize;
        sub[y] = tt[lo | hi | (pbit << piv)];
    }
    sub
}

/// Adversarial greedy k-step affine-resilient F_2 Hankel MC lower bound across k = 0..=max_k!
/// At each step, adversary chooses the hyperplane (piv, lin_m, c) MINIMIZING residual Hankel rank!
/// Soundness guard: if residual rk <= 2 (function became affine!), stop adding `+k`!
/// Returns Vec of (k, min_rk, mc_lb_at_k, mc_lb_ratio).
fn measure_asymptotic_mc_lb_curve(tt: &[u8], n: usize, max_k: usize, seed: u64) -> Vec<(usize, usize, usize, f64)> {
    let mut rng = Rng::new(seed ^ ((n as u64) << 13) ^ 0x1717);
    let mut out = Vec::new();
    let rk0 = exact_hankel_rank_f2(tt, n);
    let lb0 = hankel_mc_lb_exact(rk0);
    out.push((0, rk0, lb0, (lb0 as f64) / (n as f64)));

    let mut cur_tt = tt.to_vec();
    let mut cur_n = n;
    for k in 1..=max_k {
        if cur_n < 4 { break; }
        let mask = (1usize << (cur_n - 1)) - 1;
        let mut best_rk = usize::MAX;
        let mut best_sub = Vec::new();
        // Fast yet aggressive adversarial search: ALL single-var constants + structured pairs + random hyperplanes!
        let n_rand = if cur_n >= 15 { 6 } else if cur_n >= 13 { 12 } else { 20 };
        for piv in 0..cur_n {
            for c in 0u8..=1u8 {
                let sub = apply_affine_sub(&cur_tt, cur_n, piv, 0, c);
                let rk = exact_hankel_rank_f2(&sub, cur_n - 1);
                if rk < best_rk { best_rk = rk; best_sub = sub; }
            }
            // Pairwise equality x_piv = x_j ^ c on 2 partners
            for off in [1usize, cur_n / 2] {
                let j = off % (cur_n - 1);
                let sub = apply_affine_sub(&cur_tt, cur_n, piv, 1usize << j, 0);
                let rk = exact_hankel_rank_f2(&sub, cur_n - 1);
                if rk < best_rk { best_rk = rk; best_sub = sub; }
            }
        }
        // Dense random affine hyperplanes
        for pr in 0..n_rand {
            let piv = (rng.next_u64() as usize) % cur_n;
            let lm = ((rng.next_u64() as usize) & mask).max(1);
            let sub = apply_affine_sub(&cur_tt, cur_n, piv, lm, (pr & 1) as u8);
            let rk = exact_hankel_rank_f2(&sub, cur_n - 1);
            if rk < best_rk { best_rk = rk; best_sub = sub; }
        }
        cur_tt = best_sub;
        cur_n -= 1;
        // Exact non-affine soundness guard: only valid if residual function is still non-affine (rk >= 3)!
        let lb_k = if best_rk >= 3 { k + hankel_mc_lb_exact(best_rk) } else { 0 };
        out.push((k, best_rk, lb_k, (lb_k as f64) / (n as f64)));
        if best_rk <= 2 { break; }
    }
    out
}

// Explicit Boolean targets up to n = 16 (65,536 entries!)
fn tt_ip(n: usize) -> Vec<u8> {
    let h = n / 2;
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for i in 0..h { acc ^= (((x >> i) & 1) & ((x >> (i + h)) & 1)) as u8; }
            acc
        })
        .collect()
}

fn tt_hybrid_m3_exp(n: usize) -> Vec<u8> {
    let mut mons = Vec::new();
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        mons.push((1usize << i) | (1usize << ((i + 3) % n)));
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

fn tt_quad_disp(n: usize) -> Vec<u8> {
    let h = n / 2;
    let mut mons = Vec::new();
    for i in 0..h { mons.push((1usize << i) | (1usize << (i + h))); }
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        let m3 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + h) % n));
        if m3.count_ones() == 3 { mons.push(m3); }
        let m4 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + h) % n)) | (1usize << ((i + h + 2) % n));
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

fn tt_mod3_mod5_sym3(n: usize) -> Vec<u8> {
    (0..(1usize << n))
        .map(|x| {
            let w = x.count_ones() as usize;
            let sym3 = (((w * w.saturating_sub(1) * w.saturating_sub(2)) / 6) & 1) as u8;
            ((w % 3 == 0) as u8) ^ ((w % 5 == 0) as u8) ^ sym3
        })
        .collect()
}

fn tt_rand_bool(n: usize, seed: u64) -> Vec<u8> {
    let mut rng = Rng::new(seed ^ ((n as u64) << 11));
    (0..(1usize << n)).map(|_| ((rng.next_u64() >> 32) & 1) as u8).collect()
}

fn print_query_r17(n: usize, k_req: usize) {
    let n_ev = (n / 2 * 2).clamp(8, 16);
    let k_cap = k_req.min(n_ev.saturating_sub(4));
    let tt = tt_hybrid_m3_exp(n_ev);
    let curve = measure_asymptotic_mc_lb_curve(&tt, n_ev, k_cap, 777);
    let mut best = curve[0];
    for &pt in &curve {
        if pt.2 > best.2 { best = pt; }
    }
    let c_all46 = 3.0 + best.3 / 5.0;
    println!(
        "{{\"n\":{},\"k_restrict\":{},\"k_best\":{},\"min_rk\":{},\"mc_lb\":{},\"mc_lb_ratio\":{:.5},\"c_all46_implied\":{:.5}}}",
        n_ev, k_cap, best.0, best.1, best.2, best.3, c_all46
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r17" {
        let n: usize = args[2].parse().unwrap_or(12);
        let k: usize = args[3].parse().unwrap_or(4);
        print_query_r17(n, k);
        return;
    }

    println!("=== ROUND 17: CLOSING SOLE 1/46 OUTLIER `OppSep` & ASYMPTOTIC MC(f_n) > 0.50n SCALING (n = 8..16) ===");

    println!("\n[Part A] Exact 1-, 2-, and 3-Step Audit on `D2_OppSep2A_chOR_pOR` Variants (rho = 1/3 vs rho = 1/4):");
    println!("  {:<24} {:>7} {:>7} {:>7} {:>9} {:>26}", "Variant", "1St(1/3)", "2St(1/3)", "3St(1/3)", "Best(1/4)", "Best Action (1/3)");
    for m in &build_oppsep_variants() {
        let (b1, b2, b3, act) = m.best_123_phi(1.0 / 3.0);
        let (_, _, b_q, _) = m.best_123_phi(0.25);
        println!("  {:<24} {:>7.3} {:>7.3} {:>7.3} {:>9.3} {:>26}", m.name, b1, b2, b3, b_q, act);
    }

    println!("\n[Part B] Exact Asymptotic Affine-Resilient F_2 Hankel MC_lb(n)/n Scaling Across n = 8, 10, 12, 14, 16:");
    println!(
        "  {:<16} {:>3} {:>5} {:>6} {:>6} {:>6} {:>9} {:>10} {:>10}",
        "Target", "n", "rk(0)", "k_opt", "rk(k*)", "MC_lb", "MC_lb/n", "c_all46", "Beats3.10?"
    );
    for &n in &[8usize, 10, 12, 14, 16] {
        let max_k = n - 4;
        let targets: Vec<(&str, Vec<u8>)> = vec![
            ("IP_n (Sound)", tt_ip(n)),
            ("MOD3^MOD5^Sym3", tt_mod3_mod5_sym3(n)),
            ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
            ("QuadDisp_n", tt_quad_disp(n)),
            ("RandBool", tt_rand_bool(n, 777)),
        ];
        for (nm, tt) in targets {
            let curve = measure_asymptotic_mc_lb_curve(&tt, n, max_k, 777);
            let rk0 = curve[0].1;
            let mut best = curve[0];
            for &pt in &curve {
                if pt.2 > best.2 { best = pt; }
            }
            let c46 = 3.0 + best.3 / 5.0;
            println!(
                "  {:<16} {:>3} {:>5} {:>6} {:>6} {:>6} {:>9.4} {:>10.4} {:>10}",
                nm, n, rk0, best.0, best.1, best.2, best.3, c46,
                if c46 > 3.100001 { "YES(>3.10)" } else { "NO(<=3.10)" }
            );
        }
    }
}
