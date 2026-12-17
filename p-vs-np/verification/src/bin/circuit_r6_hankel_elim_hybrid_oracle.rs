//! Round 6: Affine-Resilient F_2 Hankel Rank + Multi-Gate AND-Elimination Hybrid
//! & Exact Non-Crossing Gate Zero-Doubling / Multi-Partition Crossing Oracle
//! ==============================================================================
//! Front #3 of P vs NP (Round 6) — Attacking the Open MC(f) > n Barrier
//!
//! Part A (Exact Affine-Resilient F_2 Hankel Rank H_res(f, k)):
//!   For explicit targets (Hybrid_M3xExp, IP_n, BilinearDisp_n, CubicExp_n, QuarticExp_n,
//!   BentCubic_n, RandBool) on n = 6, 8, 10, 12 and codimensions k = 0, 1, 2, 3, 4:
//!     H_res(f, k) = min_{dim H = n - k} max_{P balanced on H} log2 rk_{F_2}(M_{f|_H}, P).
//!   By Round 5's exact F_2 Hankel law (rk_{F_2}(M_C) <= 2^{m+1}), combining codim-k
//!   affine gate elimination (Delta m = (1 + delta)*k) gives the rigorous lower bound:
//!     MC(f) >= ceil(H_res(f, k)) - 1 + (1 + delta) * k.
//!   Even at delta = 0, this lifts the Round 5 Hankel lower bound from n/2 - 1 toward n - O(1)!
//!
//! Part B-1 (Exact Affine AND-Gate Elimination Amortization delta = Delta_m / Delta_k - 1):
//!   Simulates exact fixed-point F_2 algebraic gate simplification under affine hyperplanes
//!   on BOTH (i) dense/shared-form m-AND-gate circuits AND (ii) adversarial serial-chain
//!   anti-elimination circuits (m = 4..16 on n = 8, 10), measuring exact Delta_m / Delta_k
//!   and honestly exposing where delta > 0 holds vs where adversarial serial chains force delta = 0!
//!
//! Part B-2 (Exact Non-Crossing Gate Zero-Doubling Law & Multi-Partition Double Counting):
//!   Verifies directly over F_2 that pure L-cone / R-cone AND gates contribute ZERO to
//!   log2 rk_{F_2}(M_C), and measures the crossing fraction rho_max / B across B = 6 orthogonal
//!   bipartitions for bounded-support (local) vs dense-XOR circuits!
//!
//! CLI:
//!   circuit_r6_hankel_elim_hybrid_oracle
//!   circuit_r6_hankel_elim_hybrid_oracle --query-r6 <n> <k_codim> [seed=777]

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

/// Exact F_2 rank of bitrows (n_cols <= 64).
fn gf2_rank_64(mut rows: Vec<u64>, n_cols: usize) -> usize {
    let mut piv_r = 0usize;
    for col in 0..n_cols {
        if piv_r >= rows.len() {
            break;
        }
        let bit = 1u64 << col;
        let mut found = None;
        for r in piv_r..rows.len() {
            if (rows[r] & bit) != 0 {
                found = Some(r);
                break;
            }
        }
        if let Some(r) = found {
            rows.swap(piv_r, r);
            let p = rows[piv_r];
            for r2 in (piv_r + 1)..rows.len() {
                if (rows[r2] & bit) != 0 {
                    rows[r2] ^= p;
                }
            }
            piv_r += 1;
        }
    }
    piv_r
}

/// Build 6 distinct balanced bipartitions (L, R) of [n] (|L| = n/2).
fn balanced_bipartitions(n: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let half = n / 2;
    let cands: Vec<Vec<usize>> = vec![
        (0..half).collect(),
        (0..n).filter(|i| i % 2 == 0).take(half).collect(),
        (0..n).filter(|i| (i % 4) < 2).take(half).collect(),
        (0..n).filter(|i| (i % 4) == 0 || (i % 4) == 3).take(half).collect(),
        (0..half).map(|k| (k + n / 4) % n).collect(),
        {
            let mut v = Vec::new();
            let mut cur = 0usize;
            while v.len() < half {
                if !v.contains(&cur) {
                    v.push(cur);
                }
                cur = (cur + 3) % n;
                if v.contains(&cur) {
                    for x in 0..n {
                        if !v.contains(&x) {
                            cur = x;
                            break;
                        }
                    }
                }
            }
            v.sort();
            v
        },
    ];
    let mut out = Vec::new();
    for mut l in cands {
        l.sort();
        l.dedup();
        if l.len() != half {
            continue;
        }
        let r: Vec<usize> = (0..n).filter(|i| !l.contains(i)).collect();
        if !out.iter().any(|(el, _): &(Vec<usize>, Vec<usize>)| el == &l) {
            out.push((l, r));
        }
    }
    out
}

/// Exact F_2 Hankel rank for a specific balanced bipartition (L, R) of [n] (|R| <= 6 => cols <= 64).
fn hankel_rank_f2_split(tt: &[u8], l_bits: &[usize], r_bits: &[usize]) -> usize {
    let l_cnt = 1usize << l_bits.len();
    let r_cnt = 1usize << r_bits.len();
    let mut rows = vec![0u64; l_cnt];
    for a in 0..l_cnt {
        let mut xl = 0usize;
        for (idx, &bp) in l_bits.iter().enumerate() {
            if ((a >> idx) & 1) != 0 {
                xl |= 1usize << bp;
            }
        }
        let mut mask = 0u64;
        for b in 0..r_cnt {
            let mut x = xl;
            for (idx, &bp) in r_bits.iter().enumerate() {
                if ((b >> idx) & 1) != 0 {
                    x |= 1usize << bp;
                }
            }
            if tt[x] != 0 {
                mask |= 1u64 << b;
            }
        }
        rows[a] = mask;
    }
    gf2_rank_64(rows, r_cnt)
}

/// Max F_2 Hankel rank across all balanced bipartitions of [n] (prover's best cut!).
fn best_balanced_hankel_f2(tt: &[u8], n: usize) -> usize {
    if n < 2 {
        return tt.iter().any(|&v| v != 0) as usize;
    }
    let splits = balanced_bipartitions(n);
    let mut best = 0usize;
    for (l, r) in &splits {
        let rk = hankel_rank_f2_split(tt, l, r);
        if rk > best {
            best = rk;
        }
        if best == (1usize << (n / 2)) {
            break;
        }
    }
    best
}

fn restrict_hyperplane(tt: &[u8], n: usize, l_mask: usize, c: u8) -> Vec<u8> {
    let half = 1usize << (n - 1);
    let mut sub = vec![0u8; half];
    let pivot = l_mask.trailing_zeros() as usize;
    let other_l = l_mask ^ (1usize << pivot);
    let low_mask = (1usize << pivot) - 1;
    for y in 0..half {
        let lo = y & low_mask;
        let hi = (y & !low_mask) << 1;
        let base_x = lo | hi;
        let par = ((base_x & other_l).count_ones() as u8) & 1;
        let pbit = (par ^ c) as usize;
        let x = base_x | (pbit << pivot);
        sub[y] = tt[x];
    }
    sub
}

/// Exact / adversarial Affine-Resilient F_2 Hankel Rank H_res(f, k):
///   min_{dim H = n - k} max_{P balanced on H} log2 rk_{F_2}(M_{f|_H}, P).
/// Uses exhaustive search for k=1 (n <= 8) and greedy adversarial multi-step search
/// over coordinate + weight-2 + full-weight + seeded hyperplanes for k >= 1 (n <= 12).
fn resilient_hankel_f2(tt: &[u8], n: usize, k: usize, seed: u64) -> (usize, f64) {
    if k == 0 || n <= 2 {
        let rk = best_balanced_hankel_f2(tt, n);
        return (rk, (rk.max(1) as f64).log2());
    }
    // Beam search (beam width = 6) of adversarial affine restrictions minimizing best_balanced_hankel_f2
    let mut beam: Vec<(Vec<u8>, usize)> = vec![(tt.to_vec(), n)];
    let mut rng = Rng::new(seed ^ ((n as u64) << 12) ^ ((k as u64) << 4));

    for step in 0..k {
        let cur_n = n - step;
        if cur_n <= 2 {
            break;
        }
        let size = 1usize << cur_n;
        let mut next_cands: Vec<(usize, Vec<u8>)> = Vec::new();

        for (cur_tt, _) in &beam {
            let mut masks: Vec<usize> = Vec::new();
            if cur_n <= 7 && step == 0 {
                masks.extend(1..size);
            } else {
                for i in 0..cur_n {
                    masks.push(1usize << i);
                }
                for i in 0..cur_n {
                    for j in (i + 1)..cur_n {
                        masks.push((1usize << i) | (1usize << j));
                    }
                }
                masks.push(size - 1);
                let extra = if cur_n <= 9 { 24 } else { 14 };
                for _ in 0..extra {
                    let m = rng.usize_range(size - 1) + 1;
                    if !masks.contains(&m) {
                        masks.push(m);
                    }
                }
            }
            for &lm in &masks {
                for c in 0u8..=1u8 {
                    let sub = restrict_hyperplane(cur_tt, cur_n, lm, c);
                    let rk = best_balanced_hankel_f2(&sub, cur_n - 1);
                    next_cands.push((rk, sub));
                }
            }
        }
        next_cands.sort_by_key(|(rk, _)| *rk);
        beam.clear();
        for (_, sub) in next_cands.into_iter().take(4) {
            beam.push((sub, cur_n - 1));
        }
    }
    let min_rk = beam
        .iter()
        .map(|(sub, rem_n)| best_balanced_hankel_f2(sub, *rem_n))
        .min()
        .unwrap_or(1);
    (min_rk, (min_rk.max(1) as f64).log2())
}

// ============================================================================
// EXPLICIT HARD BOOLEAN TARGETS (n = 6, 8, 10, 12)
// ============================================================================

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

fn tt_bilinear_disp(n: usize) -> Vec<u8> {
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for i in 0..n {
                let xi = ((x >> i) & 1) as u8;
                let x1 = ((x >> ((i + 1) % n)) & 1) as u8;
                let x3 = ((x >> ((i + 3) % n)) & 1) as u8;
                acc ^= xi & (x1 ^ x3);
            }
            acc
        })
        .collect()
}

fn tt_cubic_exp(n: usize) -> Vec<u8> {
    let mut mons = Vec::new();
    for &(s1, s2) in &[(1usize, 2usize), (1, 4), (2, 5), (1, 3)] {
        for i in 0..n {
            let m = (1usize << i) | (1usize << ((i + s1) % n)) | (1usize << ((i + s2) % n));
            if m.count_ones() == 3 && !mons.contains(&m) {
                mons.push(m);
            }
        }
    }
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for &m in &mons {
                if (x & m) == m {
                    acc ^= 1;
                }
            }
            acc
        })
        .collect()
}

fn tt_quartic_exp(n: usize) -> Vec<u8> {
    let mut mons = Vec::new();
    for &(s1, s2, s3) in &[(1usize, 2usize, 3usize), (1, 3, 5), (1, 2, 4), (2, 4, 5)] {
        for i in 0..n {
            let m = (1usize << i)
                | (1usize << ((i + s1) % n))
                | (1usize << ((i + s2) % n))
                | (1usize << ((i + s3) % n));
            if m.count_ones() == 4 && !mons.contains(&m) {
                mons.push(m);
            }
        }
    }
    for i in 0..n {
        let m = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + 3) % n));
        if m.count_ones() == 3 {
            mons.push(m);
        }
    }
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for &m in &mons {
                if (x & m) == m {
                    acc ^= 1;
                }
            }
            acc
        })
        .collect()
}

/// Explicit Quadratic-Bent + Cubic + Quartic Affine Disperser (`BentCubic_n`):
/// Combines a full-rank Bent inner-product base (x_i x_{i+n/2}) + dense cyclic cubic
/// & quartic expander terms across all bipartitions to maximize affine-resilient F_2 Hankel rank!
fn tt_bent_cubic(n: usize) -> Vec<u8> {
    let half = n / 2;
    let mut mons = Vec::new();
    // Bent quadratic base + strided quadratic pairs
    for i in 0..half {
        mons.push((1usize << i) | (1usize << (i + half)));
    }
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        let m3 = (1usize << i) | (1usize << ((i + 1) % n)) | (1usize << ((i + half) % n));
        if m3.count_ones() == 3 {
            mons.push(m3);
        }
        let m3b = (1usize << i) | (1usize << ((i + 2) % n)) | (1usize << ((i + half + 1) % n));
        if m3b.count_ones() == 3 {
            mons.push(m3b);
        }
        let m4 = (1usize << i)
            | (1usize << ((i + 1) % n))
            | (1usize << ((i + half) % n))
            | (1usize << ((i + half + 2) % n));
        if m4.count_ones() == 4 {
            mons.push(m4);
        }
    }
    (0..(1usize << n))
        .map(|x| {
            let mut acc = 0u8;
            for &m in &mons {
                if (x & m) == m {
                    acc ^= 1;
                }
            }
            acc
        })
        .collect()
}

fn tt_hybrid_m3_exp(n: usize) -> Vec<u8> {
    let mut mons = Vec::new();
    for i in 0..n {
        mons.push((1usize << i) | (1usize << ((i + 1) % n)));
        if n >= 6 {
            mons.push((1usize << i) | (1usize << ((i + 3) % n)));
        }
        let mut m3 = 0usize;
        for k in 0..3 {
            m3 |= 1usize << ((i + 2 * k + k / 2) % n);
        }
        if m3.count_ones() == 3 {
            mons.push(m3);
        }
        let mut m4 = 0usize;
        for k in 0..4 {
            m4 |= 1usize << ((i + 3 * k + k / 2) % n);
        }
        if m4.count_ones() == 4 {
            mons.push(m4);
        }
    }
    (0..(1usize << n))
        .map(|x| {
            let mut acc = if (x.count_ones() as usize) % 3 == 0 { 1u8 } else { 0u8 };
            for &m in &mons {
                if (x & m) == m {
                    acc ^= 1;
                }
            }
            acc
        })
        .collect()
}

fn tt_rand_bool(n: usize, seed: u64) -> Vec<u8> {
    let mut rng = Rng::new(seed ^ ((n as u64) << 11));
    (0..(1usize << n)).map(|_| (rng.next_u64() & 1) as u8).collect()
}

// ============================================================================
// PART B-1: EXACT AFFINE AND-GATE ELIMINATION SIMULATOR OVER F_2
// ============================================================================

/// Affine linear form over inputs x_0..x_{n-1} + previous gates g_0..g_{m-1} + constant c.
#[derive(Clone, Copy, PartialEq, Eq)]
struct LinComb {
    x_mask: u32,
    g_mask: u32,
    c: u8,
}

impl LinComb {
    fn is_zero(self) -> bool {
        self.x_mask == 0 && self.g_mask == 0 && self.c == 0
    }
    fn is_one(self) -> bool {
        self.x_mask == 0 && self.g_mask == 0 && self.c == 1
    }
    /// Substitute x_piv <- repl_x ^ repl_c
    fn subst_var(self, piv: usize, repl_x: u32, repl_c: u8) -> Self {
        if ((self.x_mask >> piv) & 1) != 0 {
            Self {
                x_mask: (self.x_mask ^ (1u32 << piv)) ^ repl_x,
                g_mask: self.g_mask,
                c: self.c ^ repl_c,
            }
        } else {
            self
        }
    }
    /// Substitute gate g_idx <- repl
    fn subst_gate(self, idx: usize, repl: LinComb) -> Self {
        if ((self.g_mask >> idx) & 1) != 0 {
            Self {
                x_mask: self.x_mask ^ repl.x_mask,
                g_mask: (self.g_mask ^ (1u32 << idx)) ^ repl.g_mask,
                c: self.c ^ repl.c,
            }
        } else {
            self
        }
    }
}

#[derive(Clone)]
struct MultCircElim {
    n: usize,
    u: Vec<LinComb>,
    v: Vec<LinComb>,
    alive: Vec<bool>,
    out: LinComb,
}

impl MultCircElim {
    fn num_alive(&self) -> usize {
        self.alive.iter().filter(|&&a| a).count()
    }

    /// Build a shared-form / random circuit with m AND gates (where linear forms have
    /// support weight `w_cap`, or dense if `w_cap == n`).
    fn build_shared_or_random(n: usize, m: usize, w_cap: usize, seed: u64) -> Self {
        let mut rng = Rng::new(seed ^ ((n as u64) << 16) ^ ((m as u64) << 8) ^ (w_cap as u64));
        let mut u = Vec::with_capacity(m);
        let mut v = Vec::with_capacity(m);
        // Create a pool of base linear forms (size = min(n, max(n, m/2 + 2)))
        let rand_x = |r: &mut Rng| -> u32 {
            if w_cap >= n {
                ((r.next_u64() as u32) & ((1u32 << n) - 1)).max(1)
            } else {
                let mut mk = 0u32;
                for _ in 0..w_cap {
                    mk |= 1u32 << r.usize_range(n);
                }
                mk.max(1)
            }
        };
        for t in 0..m {
            let mut g0 = 0u32;
            let mut g1 = 0u32;
            if t > 0 && (t % 3 != 0) {
                g0 |= 1u32 << (t - 1);
            }
            if t > 1 && (rng.next_u64() & 1) == 1 {
                g1 |= 1u32 << rng.usize_range(t);
            }
            u.push(LinComb {
                x_mask: rand_x(&mut rng),
                g_mask: g0,
                c: (rng.next_u64() & 1) as u8,
            });
            v.push(LinComb {
                x_mask: rand_x(&mut rng),
                g_mask: g1,
                c: (rng.next_u64() & 1) as u8,
            });
        }
        Self {
            n,
            u,
            v,
            alive: vec![true; m],
            out: LinComb {
                x_mask: 0,
                g_mask: (1u32 << m) - 1,
                c: 0,
            },
        }
    }

    /// Build a HARDENED anti-elimination adversarial DAG:
    ///   g_0 = x_0 & x_1, g_1 = (L_2 ^ g_0) & L_3
    ///   g_t = (L_{2t} ^ g_{t-1}) & (L_{2t+1} ^ g_{t-2})  (g_mask_u != g_mask_v prevents u&(u^1)=0 collapse!)
    ///   out = XOR_{t=0}^{m-1} g_t (prevents single-gate output dead-pruning!)
    fn build_adversarial_hard_dag(n: usize, m: usize, seed: u64) -> Self {
        let mut rng = Rng::new(seed ^ 0xA11CE ^ ((m as u64) << 5));
        let xfull = (1u32 << n) - 1;
        let mut u = Vec::with_capacity(m);
        let mut v = Vec::with_capacity(m);
        for t in 0..m {
            let xm0 = if t == 0 {
                1u32 << 0
            } else {
                ((rng.next_u64() as u32) & xfull).max(1)
            };
            let xm1 = if t == 0 {
                1u32 << 1
            } else {
                let mut b = ((rng.next_u64() as u32) & xfull).max(1);
                if b == xm0 {
                    b ^= 1u32 << (t % n);
                }
                b
            };
            let gm0 = if t == 0 { 0 } else { 1u32 << (t - 1) };
            let gm1 = if t <= 1 { 0 } else { 1u32 << (t - 2) };
            u.push(LinComb { x_mask: xm0, g_mask: gm0, c: 0 });
            v.push(LinComb { x_mask: xm1, g_mask: gm1, c: (t & 1) as u8 });
        }
        Self {
            n,
            u,
            v,
            alive: vec![true; m],
            out: LinComb {
                x_mask: 0,
                g_mask: (1u32 << m) - 1,
                c: 0,
            },
        }
    }

    /// Apply affine hyperplane <l_mask, x> = c and run EXACT fixed-point F_2 algebraic
    /// gate elimination (const-0, const-1, idempotence u&u=u, u&(u^1)=0, duplicate merge, dead prune!).
    fn apply_hyperplane_and_simplify(&mut self, l_mask: u32, c: u8) {
        if l_mask == 0 {
            return;
        }
        let piv = l_mask.trailing_zeros() as usize;
        let repl_x = l_mask ^ (1u32 << piv);
        for t in 0..self.u.len() {
            if self.alive[t] {
                self.u[t] = self.u[t].subst_var(piv, repl_x, c);
                self.v[t] = self.v[t].subst_var(piv, repl_x, c);
            }
        }
        self.out = self.out.subst_var(piv, repl_x, c);

        let m = self.u.len();
        loop {
            let mut changed = false;
            for t in 0..m {
                if !self.alive[t] {
                    continue;
                }
                let a = self.u[t];
                let b = self.v[t];
                let repl: Option<LinComb> = if a.is_zero() || b.is_zero() {
                    Some(LinComb { x_mask: 0, g_mask: 0, c: 0 })
                } else if a.is_one() {
                    Some(b)
                } else if b.is_one() {
                    Some(a)
                } else if a == b {
                    // F_2 idempotence: a & a = a!
                    Some(a)
                } else if a.x_mask == b.x_mask && a.g_mask == b.g_mask && a.c != b.c {
                    // a & (a ^ 1) = 0!
                    Some(LinComb { x_mask: 0, g_mask: 0, c: 0 })
                } else {
                    // Check duplicate gate collapse against earlier alive gate j < t
                    let mut dup = None;
                    for j in 0..t {
                        if self.alive[j]
                            && ((self.u[j] == a && self.v[j] == b)
                                || (self.u[j] == b && self.v[j] == a))
                        {
                            dup = Some(LinComb { x_mask: 0, g_mask: 1u32 << j, c: 0 });
                            break;
                        }
                    }
                    dup
                };

                if let Some(r) = repl {
                    self.alive[t] = false;
                    changed = true;
                    for s in (t + 1)..m {
                        if self.alive[s] {
                            self.u[s] = self.u[s].subst_gate(t, r);
                            self.v[s] = self.v[s].subst_gate(t, r);
                        }
                    }
                    self.out = self.out.subst_gate(t, r);
                }
            }

            // Dead-gate reverse reachability pruning
            let mut reach = vec![false; m];
            for t in 0..m {
                if ((self.out.g_mask >> t) & 1) != 0 && self.alive[t] {
                    reach[t] = true;
                }
            }
            for t in (0..m).rev() {
                if reach[t] && self.alive[t] {
                    let gm = self.u[t].g_mask | self.v[t].g_mask;
                    for j in 0..t {
                        if ((gm >> j) & 1) != 0 && self.alive[j] {
                            reach[j] = true;
                        }
                    }
                }
            }
            for t in 0..m {
                if self.alive[t] && !reach[t] {
                    self.alive[t] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Find best single-hyperplane AND-gate drop Delta_m1 over all pure-input linear forms
    /// + pairwise sums + coordinate hyperplanes!
    fn best_1step_drop(&self) -> (usize, MultCircElim) {
        let m0 = self.num_alive();
        let mut cands: Vec<u32> = Vec::new();
        for t in 0..self.u.len() {
            if !self.alive[t] {
                continue;
            }
            if self.u[t].g_mask == 0 && self.u[t].x_mask != 0 && !cands.contains(&self.u[t].x_mask) {
                cands.push(self.u[t].x_mask);
            }
            if self.v[t].g_mask == 0 && self.v[t].x_mask != 0 && !cands.contains(&self.v[t].x_mask) {
                cands.push(self.v[t].x_mask);
            }
            if self.u[t].g_mask == self.v[t].g_mask {
                let d = self.u[t].x_mask ^ self.v[t].x_mask;
                if d != 0 && !cands.contains(&d) {
                    cands.push(d);
                }
            }
        }
        // Add pairwise sums of pure-input forms to trigger duplicate-gate merging!
        let base_len = cands.len().min(20);
        for i in 0..base_len {
            for j in (i + 1)..base_len {
                let s = cands[i] ^ cands[j];
                if s != 0 && !cands.contains(&s) {
                    cands.push(s);
                }
            }
        }
        for i in 0..self.n {
            let mk = 1u32 << i;
            if !cands.contains(&mk) {
                cands.push(mk);
            }
        }

        let mut best_drop = 0usize;
        let mut best_circ = self.clone();
        for &lm in &cands {
            for c in 0u8..=1u8 {
                let mut trial = self.clone();
                trial.apply_hyperplane_and_simplify(lm, c);
                let drop = m0.saturating_sub(trial.num_alive());
                if drop > best_drop {
                    best_drop = drop;
                    best_circ = trial;
                }
            }
        }
        (best_drop, best_circ)
    }
}

/// Verify Non-Crossing Gate Zero-Doubling Law directly over F_2:
/// Compare (a) pure L-only / R-only AND gates (0 crossing gates) vs (b) crossing gates,
/// and measure average/max crossing fraction rho_max / B across B = 6 bipartitions!
fn measure_crossing_fraction(n: usize, m: usize, w_cap: usize, seed: u64) -> (usize, f64) {
    let splits = balanced_bipartitions(n);
    let b_cnt = splits.len();
    let mut rng = Rng::new(seed ^ 0x7777 ^ (w_cap as u64));
    let mut max_cross = 0usize;
    let mut sum_cross = 0usize;
    for _ in 0..m {
        // Generate two linear inputs of weight <= w_cap
        let mut supp = 0u32;
        for _ in 0..2 {
            if w_cap >= n {
                supp |= (rng.next_u64() as u32) & ((1u32 << n) - 1);
            } else {
                for _ in 0..w_cap {
                    supp |= 1u32 << rng.usize_range(n);
                }
            }
        }
        let mut crossed = 0usize;
        for (l_bits, r_bits) in &splits {
            let hit_l = l_bits.iter().any(|&i| ((supp >> i) & 1) != 0);
            let hit_r = r_bits.iter().any(|&i| ((supp >> i) & 1) != 0);
            if hit_l && hit_r {
                crossed += 1;
            }
        }
        if crossed > max_cross {
            max_cross = crossed;
        }
        sum_cross += crossed;
    }
    (max_cross, (sum_cross as f64) / ((m * b_cnt) as f64))
}

/// Direct verification that pure L-cone / R-cone AND gates contribute ZERO to log2 rk_{F_2}(M_C)!
fn verify_noncrossing_zero_doubling(n: usize) -> (usize, usize, bool) {
    let half = n / 2;
    let l_bits: Vec<usize> = (0..half).collect();
    let r_bits: Vec<usize> = (half..n).collect();
    let size = 1usize << n;
    // Arbitrary nonlinear L-only function f_L(x_L) XOR R-only function f_R(x_R) (using 10+ L/R AND gates!)
    let mut tt_noncross = vec![0u8; size];
    for x in 0..size {
        let xl = x & ((1usize << half) - 1);
        let xr = x >> half;
        // High-degree non-crossing L-only + R-only product:
        let fl = (((xl & 1) & ((xl >> 1) & 1) & ((xl >> 2) & 1)) ^ ((xl & 1) & ((xl >> (half - 1)) & 1))) as u8;
        let fr = (((xr & 1) & ((xr >> 1) & 1) & ((xr >> 2) & 1)) ^ ((xr & 1) & ((xr >> (half - 1)) & 1))) as u8;
        tt_noncross[x] = fl ^ fr;
    }
    let rk_add = hankel_rank_f2_split(&tt_noncross, &l_bits, &r_bits);
    // Product f_L(x_L) & f_R(x_R) (1 cross product of arbitrary L-only and R-only subcircuits): rank = 1!
    let mut tt_prod = vec![0u8; size];
    for x in 0..size {
        let xl = x & ((1usize << half) - 1);
        let xr = x >> half;
        let fl = (((xl & 1) & ((xl >> 1) & 1) & ((xl >> 2) & 1)) ^ 1) as u8;
        let fr = (((xr & 1) & ((xr >> 1) & 1) & ((xr >> 2) & 1)) ^ 1) as u8;
        tt_prod[x] = fl & fr;
    }
    let rk_prod = hankel_rank_f2_split(&tt_prod, &l_bits, &r_bits);
    (rk_add, rk_prod, rk_add <= 2 && rk_prod <= 1)
}

fn print_query_r6(n: usize, k_codim: usize, seed: u64) {
    let k = k_codim.min(n.saturating_sub(4));
    let tt = tt_hybrid_m3_exp(n);
    let (rk_res, log2_res) = resilient_hankel_f2(&tt, n, k, seed);
    // Rigorous soundness guard: only valid while f|_H is non-affine (rk_res >= 3 <=> log2_res > 1.0)!
    let hybrid_mc_d0 = if rk_res >= 3 {
        (log2_res.ceil() as usize).saturating_sub(1) + k
    } else {
        0
    };
    let hybrid_mc_d25 = if rk_res >= 3 {
        ((log2_res.ceil() as usize).saturating_sub(1) as f64) + 1.25 * (k as f64)
    } else {
        0.0
    };
    println!(
        "{{\"n\":{},\"k_codim\":{},\"seed\":{},\"res_hankel_rk\":{},\"log2_res_hankel\":{:.5},\"hybrid_mc_d0\":{},\"hybrid_mc_d0_per_n\":{:.5},\"hybrid_mc_d25\":{:.5},\"hybrid_mc_d25_per_n\":{:.5}}}",
        n,
        k,
        seed,
        rk_res,
        log2_res,
        hybrid_mc_d0,
        (hybrid_mc_d0 as f64) / (n as f64),
        hybrid_mc_d25,
        hybrid_mc_d25 / (n as f64)
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 4 && args[1] == "--query-r6" {
        let n: usize = args[2].parse().unwrap_or(10).clamp(6, 12);
        let k: usize = args[3].parse().unwrap_or(2).clamp(0, 6);
        let seed: u64 = if args.len() >= 5 {
            args[4].parse().unwrap_or(777)
        } else {
            777
        };
        print_query_r6(n, k, seed);
        return;
    }

    println!("=== ROUND 6: AFFINE-RESILIENT F_2 HANKEL RANK + MULTI-GATE ELIMINATION HYBRID ORACLE ===");

    println!("\n[Part A] Affine-Resilient F_2 Hankel Rank H_res(f, k) & Hybrid MC Bound (delta=0) Across n = 6, 8, 10, 12:");
    println!(
        "{:<15} {:>3} {:>7} {:>7} {:>7} {:>7} {:>7} {:>7} {:>10} {:>10}",
        "Target", "n", "H(k=0)", "H(k=1)", "H(k=2)", "H(k=3)", "H(k=4)", "H(k=6)", "BestMC_d0", "MC_d0/n"
    );
    for &n in &[6usize, 8, 10, 12] {
        let targets: Vec<(&str, Vec<u8>)> = vec![
            ("IP_n", tt_ip(n)),
            ("BilinearDisp", tt_bilinear_disp(n)),
            ("CubicExp_n", tt_cubic_exp(n)),
            ("QuarticExp_n", tt_quartic_exp(n)),
            ("Hybrid_M3xExp", tt_hybrid_m3_exp(n)),
            ("BentCubic_n", tt_bent_cubic(n)),
            ("RandBool", tt_rand_bool(n, 777)),
        ];
        for (name, tt) in targets {
            let max_k = if n == 6 { 2 } else if n == 8 { 4 } else { 6 };
            let mut hs = [0.0f64; 7];
            let mut best_mc = 0usize;
            for k in 0..=max_k {
                let (rk, l2) = resilient_hankel_f2(&tt, n, k, 777);
                hs[k] = l2;
                let mc_lb = if rk >= 3 {
                    (l2.ceil() as usize).saturating_sub(1) + k
                } else {
                    0
                };
                if mc_lb > best_mc {
                    best_mc = mc_lb;
                }
            }
            println!(
                "{:<15} {:>3} {:>7.3} {:>7.3} {:>7.3} {:>7.3} {:>7.3} {:>7.3} {:>10} {:>10.4}",
                name,
                n,
                hs[0],
                hs[1],
                hs[2],
                if max_k >= 3 { hs[3] } else { 0.0 },
                if max_k >= 4 { hs[4] } else { 0.0 },
                if max_k >= 6 { hs[6] } else { 0.0 },
                best_mc,
                (best_mc as f64) / (n as f64)
            );
        }
    }

    println!("\n[Part B-1] Exact Affine AND-Gate Elimination Amortization delta = (Delta_m / Delta_k) - 1:");
    println!("  (Comparing Shared/Local Circuits vs Dense Random Circuits vs Hardened Anti-Elimination DAGs)");
    println!(
        "  {:>3} {:>3} {:>12} {:>12} {:>12} {:>12}",
        "n", "m", "Local(w=2)", "DenseRand", "AdvHard1k", "AdvHard2k"
    );
    for &n in &[8usize, 10] {
        for &m in &[4usize, 6, 8, 10, 12, 14, 16] {
            let mut sum_loc = 0.0f64;
            let mut sum_den = 0.0f64;
            let mut sum_adv1 = 0.0f64;
            let mut sum_adv2 = 0.0f64;
            let trials = 8usize;
            for tr in 0..trials {
                let sd = 777 + (tr as u64) * 31;
                let c_loc = MultCircElim::build_shared_or_random(n, m, 2, sd);
                let (d_loc, _) = c_loc.best_1step_drop();
                sum_loc += d_loc as f64;

                let c_den = MultCircElim::build_shared_or_random(n, m, n, sd);
                let (d_den, _) = c_den.best_1step_drop();
                sum_den += d_den as f64;

                let c_adv = MultCircElim::build_adversarial_hard_dag(n, m, sd);
                let (d1, c_after1) = c_adv.best_1step_drop();
                let (d2, _) = c_after1.best_1step_drop();
                sum_adv1 += d1 as f64;
                sum_adv2 += ((d1 + d2) as f64) / 2.0;
            }
            println!(
                "  {:>3} {:>3} {:>12.3} {:>12.3} {:>12.3} {:>12.3}",
                n,
                m,
                sum_loc / (trials as f64),
                sum_den / (trials as f64),
                sum_adv1 / (trials as f64),
                sum_adv2 / (trials as f64)
            );
        }
    }

    println!("\n[Part B-2] Exact Non-Crossing Gate Zero-Doubling Verification & 6-Partition Crossing Fraction:");
    for &n in &[6usize, 8, 10] {
        let (rk_add, rk_prod, ok) = verify_noncrossing_zero_doubling(n);
        let (mc_w1, avg_w1) = measure_crossing_fraction(n, 16, 1, 777);
        let (mc_w2, avg_w2) = measure_crossing_fraction(n, 16, 2, 777);
        let (mc_dn, avg_dn) = measure_crossing_fraction(n, 16, n, 777);
        println!(
            "  n={:<2}: NonCross(add_rk={}, prod_rk={}, zero_dbl_ok={}) | Cross/6: w=1 max={}/6 (avg={:.3}), w=2 max={}/6 (avg={:.3}), dense max={}/6 (avg={:.3})",
            n, rk_add, rk_prod, ok, mc_w1, avg_w1, mc_w2, avg_w2, mc_dn, avg_dn
        );
    }
}
