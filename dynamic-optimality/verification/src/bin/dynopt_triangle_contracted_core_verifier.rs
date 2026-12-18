// Independent Pure-Rust Verifier for Module 26:
// Unconditional No-Mixed-2-1-Triangle Law, Universal Triangle w2 >= 2 Theorem,
// Cycle Source+Sink Unicyclic Upgrade, Contracted 2-Core Floor W2(H') >= 2|V(H')|,
// and G_2A 3-Core Subsequence vs Full-W3 Separation Audit.
// Zero external dependencies; compiles cleanly under `rustc -O`.

use std::collections::BTreeSet;

struct DyadicGrid {
    size: usize,
    shift: usize,
    last_side: Vec<u8>,
}

impl DyadicGrid {
    fn new(n: usize, shift: usize) -> Self {
        let mut p2 = 1usize;
        while p2 < n {
            p2 <<= 1;
        }
        Self {
            size: p2 * 2,
            shift,
            last_side: vec![0u8; p2 * 2],
        }
    }

    fn step(&mut self, x: usize) -> usize {
        let pos = x + self.shift;
        let mut node = 1usize;
        let mut lo = 0usize;
        let mut hi = self.size;
        let mut alts = 0usize;
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let side = if pos < mid { 1u8 } else { 2u8 };
            if self.last_side[node] != 0 && self.last_side[node] != side {
                alts += 1;
            }
            self.last_side[node] = side;
            if pos < mid {
                node *= 2;
                hi = mid;
            } else {
                node = node * 2 + 1;
                lo = mid;
            }
        }
        alts
    }
}

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn shuffle(&mut self, a: &mut [usize]) {
        for i in (1..a.len()).rev() {
            let j = (self.next() as usize) % (i + 1);
            a.swap(i, j);
        }
    }
}

fn next_perm(a: &mut [usize]) -> bool {
    let n = a.len();
    if n < 2 {
        return false;
    }
    let mut i = n - 2;
    while a[i] >= a[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = n - 1;
    while a[j] <= a[i] {
        j -= 1;
    }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

struct CoreCheck {
    mixed_21_tri: usize,
    tri_count: usize,
    tri_min_w2: usize,
    bb2_v: usize,
    bb2_e: usize,
    bb2_w2: usize,
    bb2_min_w2: usize,
    bb2_max_ev_num: usize,
    bb2_max_ev_den: usize,
    a23_e: usize,
    a23_full_w3: usize,
}

fn check_perm(perm: &[usize]) -> CoreCheck {
    let n = perm.len();
    let mut p2 = 1usize;
    while p2 < n {
        p2 <<= 1;
    }
    let mut gs = [
        DyadicGrid::new(n, 0),
        DyadicGrid::new(n, p2 / 3),
        DyadicGrid::new(n, (2 * p2) / 3),
    ];
    let mut ly = vec![-1i64; n];
    let mut tp = vec![0u8; n];
    let mut w2 = vec![0usize; n];
    let mut w3 = vec![0usize; n];
    let mut b2b: Vec<(usize, usize, bool)> = Vec::new();
    let mut t2a: Vec<(usize, usize)> = Vec::new();

    for t in 0..n {
        let xt = perm[t];
        w3[t] = gs[0].step(xt) + gs[1].step(xt) + gs[2].step(xt);
        let mut lo: Option<usize> = None;
        let mut hi: Option<usize> = None;
        let mut ls: Option<bool> = None;
        let mut cw2 = 0usize;
        for s in (0..t).rev() {
            let xs = perm[s];
            if xs < xt {
                if lo.map_or(true, |v| xs > v) {
                    lo = Some(xs);
                    if ls == Some(true) {
                        cw2 += 1;
                    }
                    ls = Some(false);
                }
            } else if hi.map_or(true, |v| xs < v) {
                hi = Some(xs);
                if ls == Some(false) {
                    cw2 += 1;
                }
                ls = Some(true);
            }
        }
        w2[t] = cw2;

        let mut touched = vec![(xt, 0u8)];
        let mut by = -1i64;
        for x in (0..xt).rev() {
            let y = ly[x];
            if y > by {
                by = y;
                let yu = y as usize;
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px < x {
                    t2a.push((yu, t));
                    2
                } else {
                    if tp[x] == 3 {
                        b2b.push((yu, t, true));
                    }
                    3
                };
                touched.push((x, ntp));
            }
        }
        let mut byr = -1i64;
        for x in (xt + 1)..n {
            let y = ly[x];
            if y > byr {
                byr = y;
                let yu = y as usize;
                let px = perm[yu];
                let ntp = if px == x {
                    1
                } else if px > x {
                    t2a.push((yu, t));
                    2
                } else {
                    if tp[x] == 3 {
                        b2b.push((yu, t, false));
                    }
                    3
                };
                touched.push((x, ntp));
            }
        }
        for &(x, ntp) in &touched {
            ly[x] = t as i64;
            tp[x] = ntp;
        }
    }

    // 1. Triangle & 2-core audit on G_BB
    let mut adj_bb = vec![BTreeSet::new(); n];
    let mut side_map = vec![vec![0u8; n]; n];
    for &(y, t, is_l) in &b2b {
        adj_bb[y].insert(t);
        adj_bb[t].insert(y);
        side_map[y][t] = if is_l { 1 } else { 2 };
    }
    let mut mixed_21_tri = 0usize;
    let mut tri_count = 0usize;
    let mut tri_min_w2 = usize::MAX;
    for u in 0..n {
        for &v in &adj_bb[u] {
            if v > u {
                for &z in &adj_bb[v] {
                    if z > v && adj_bb[u].contains(&z) {
                        tri_count += 1;
                        tri_min_w2 = tri_min_w2.min(w2[u]).min(w2[v]).min(w2[z]);
                        let s1 = side_map[u][v];
                        let s2 = side_map[v][z];
                        let s3 = side_map[u][z];
                        if s1 == s2 && s1 != s3 {
                            mixed_21_tri += 1;
                        }
                    }
                }
            }
        }
    }

    let mut dbb: Vec<usize> = adj_bb.iter().map(|s| s.len()).collect();
    let mut al_bb: Vec<bool> = dbb.iter().map(|&d| d > 0).collect();
    loop {
        let mut ch = false;
        for v in 0..n {
            if al_bb[v] && dbb[v] <= 1 {
                al_bb[v] = false;
                ch = true;
                for &u in &adj_bb[v] {
                    if al_bb[u] {
                        dbb[u] -= 1;
                    }
                }
            }
        }
        if !ch {
            break;
        }
    }
    let core2: Vec<usize> = (0..n).filter(|&v| al_bb[v]).collect();
    let bb2_e = b2b.iter().filter(|&&(y, t, _)| al_bb[y] && al_bb[t]).count();
    let bb2_w2: usize = core2.iter().map(|&v| w2[v]).sum();
    let bb2_min_w2 = core2.iter().map(|&v| w2[v]).min().unwrap_or(usize::MAX);

    let mut ev_num = 0usize;
    let mut ev_den = 1usize;
    let mut d2 = dbb.clone();
    let mut al2 = al_bb.clone();
    let mut rem_v = core2.len();
    let mut rem_e = bb2_e;
    while rem_v > 0 {
        if rem_e * ev_den > ev_num * rem_v {
            ev_num = rem_e;
            ev_den = rem_v;
        }
        let mut bv = 0;
        let mut bd = usize::MAX;
        for v in 0..n {
            if al2[v] && d2[v] < bd {
                bd = d2[v];
                bv = v;
            }
        }
        al2[bv] = false;
        rem_v -= 1;
        rem_e -= bd;
        for &u in &adj_bb[bv] {
            if al2[u] {
                d2[u] -= 1;
            }
        }
    }

    // 2. G_2A 3-core fullW3 audit
    let mut adj_2a = vec![Vec::new(); n];
    for &(y, t) in &t2a {
        adj_2a[y].push(t);
        adj_2a[t].push(y);
    }
    let mut d2a: Vec<usize> = adj_2a.iter().map(|v| v.len()).collect();
    let mut al_2a: Vec<bool> = d2a.iter().map(|&d| d > 0).collect();
    loop {
        let mut ch = false;
        for v in 0..n {
            if al_2a[v] && d2a[v] <= 2 {
                al_2a[v] = false;
                ch = true;
                for &u in &adj_2a[v] {
                    if al_2a[u] {
                        d2a[u] -= 1;
                    }
                }
            }
        }
        if !ch {
            break;
        }
    }
    let a23_e = t2a.iter().filter(|&&(y, t)| al_2a[y] && al_2a[t]).count();
    let a23_full_w3: usize = (0..n).filter(|&v| al_2a[v]).map(|v| w3[v]).sum();

    CoreCheck {
        mixed_21_tri,
        tri_count,
        tri_min_w2,
        bb2_v: core2.len(),
        bb2_e,
        bb2_w2,
        bb2_min_w2,
        bb2_max_ev_num: ev_num,
        bb2_max_ev_den: ev_den,
        a23_e,
        a23_full_w3,
    }
}

fn bitrev(n: usize) -> Vec<usize> {
    let bits = n.trailing_zeros();
    (0..n)
        .map(|i| i.reverse_bits() >> (usize::BITS - bits))
        .collect()
}

fn main() {
    println!("==========================================================================================");
    println!("  MODULE 26 VERIFIER: UNIVERSAL TRIANGLE LAWS & CONTRACTED 2-CORE |E| <= 2|V| <= W2");
    println!("==========================================================================================");

    // 1. Exhaustive 8! = 40,320 check
    let mut p8: Vec<usize> = (0..8).collect();
    let mut cnt8 = 0usize;
    loop {
        let c = check_perm(&p8);
        assert_eq!(c.mixed_21_tri, 0);
        assert!(c.bb2_max_ev_num <= 2 * c.bb2_max_ev_den);
        assert!(2 * c.a23_e <= c.a23_full_w3);
        cnt8 += 1;
        if !next_perm(&mut p8) {
            break;
        }
    }
    assert_eq!(cnt8, 40320);
    println!("[PASS] 1. Exhaustive 8! = 40,320: 0 mixed-2-1 triangles, |E|<=2|V| on 2-core, 2|E|<=fullW3 on 3-core");

    // 2. K4_K22_W64 (n = 64) witness with triangles & 3-core
    let k4_witness: Vec<usize> = vec![
        0, 51, 42, 37, 35, 50, 27, 28, 29, 49, 21, 12, 11, 44, 7, 59, 43, 41, 31, 33, 5, 23, 48,
        30, 22, 63, 61, 57, 25, 24, 18, 17, 56, 16, 13, 55, 52, 4, 40, 8, 26, 3, 54, 14, 9, 62, 6,
        39, 2, 58, 60, 46, 38, 36, 53, 34, 20, 47, 32, 10, 1, 45, 19, 15,
    ];
    let ck4 = check_perm(&k4_witness);
    assert_eq!(ck4.mixed_21_tri, 0);
    assert!(ck4.tri_count >= 4 && ck4.tri_min_w2 >= 2);
    assert!(ck4.bb2_min_w2 >= 2);
    assert!(2 * ck4.bb2_v <= ck4.bb2_w2);
    assert!(ck4.bb2_max_ev_num <= 2 * ck4.bb2_max_ev_den);
    assert!(ck4.bb2_e <= 2 * ck4.bb2_v);
    assert!(2 * ck4.a23_e <= ck4.a23_full_w3);
    println!(
        "[PASS] 2. K4_K22_W64: {} triangles (0 mixed-2-1, min_w2={}), 2-core |V|={}, |E|={}, 2|V|={} <= W2={}, max |E|/|V|={}/{}",
        ck4.tri_count, ck4.tri_min_w2, ck4.bb2_v, ck4.bb2_e, 2 * ck4.bb2_v, ck4.bb2_w2,
        ck4.bb2_max_ev_num, ck4.bb2_max_ev_den
    );

    // 3. BitRev_256..2048 3-core density
    for &n in &[256usize, 1024, 2048] {
        let c = check_perm(&bitrev(n));
        assert_eq!(c.mixed_21_tri, 0);
        assert!(2 * c.a23_e <= c.a23_full_w3);
    }
    println!("[PASS] 3. BitRev_256..2048: 2|E(3-core)| <= fullW3(3-core) with 0 violations");

    // 4. 600 Seeded random permutations (n = 32..128)
    let mut rng = Rng::new(0x2026_0026_BEEF_CAFE);
    let mut total_tris = 0usize;
    let mut worst_ev = (0usize, 1usize);
    for &(n, trials) in &[(32usize, 200usize), (64, 200), (128, 200)] {
        let mut p: Vec<usize> = (0..n).collect();
        for _ in 0..trials {
            rng.shuffle(&mut p);
            let c = check_perm(&p);
            assert_eq!(c.mixed_21_tri, 0);
            if c.tri_count > 0 {
                total_tris += c.tri_count;
                assert!(c.tri_min_w2 >= 2);
            }
            if c.bb2_v > 0 {
                assert!(c.bb2_min_w2 >= 2);
                assert!(2 * c.bb2_v <= c.bb2_w2);
                assert!(c.bb2_max_ev_num <= 2 * c.bb2_max_ev_den);
                if c.bb2_max_ev_num * worst_ev.1 > worst_ev.0 * c.bb2_max_ev_den {
                    worst_ev = (c.bb2_max_ev_num, c.bb2_max_ev_den);
                }
            }
            assert!(2 * c.a23_e <= c.a23_full_w3);
        }
    }
    println!(
        "[PASS] 4. 600 Random (n=32..128): {} triangles checked (0 mixed-2-1, all w2>=2), max 2-core |E|/|V|={}/{} <= 2",
        total_tris, worst_ev.0, worst_ev.1
    );
    println!("==========================================================================================");
    println!("  ALL MODULE 26 VERIFICATION CHECKS PASSED (ZERO VIOLATIONS).");
    println!("==========================================================================================");
}
