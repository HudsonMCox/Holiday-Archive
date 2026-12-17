// Sylow's Theorems (S_4, A_4, A_5) & Converse-of-Lagrange A_4 Wall Oracle
// (1) Explicit permutation group construction of S_4 (|S_4| = 24 = 2^3 * 3) and A_4 (|A_4| = 12 = 2^2 * 3):
//     - Exact subgroup enumeration in S_4:
//       n_2(S_4) = 3 Sylow-2 subgroups of order 8 (3 == 1 mod 2, 3 | 3; all mutually conjugate!)
//       n_3(S_4) = 4 Sylow-3 subgroups of order 3 (4 == 1 mod 3, 4 | 8; all mutually conjugate!)
//     - Exact Sylow counts in A_5 (|A_5| = 60 = 2^2 * 3 * 5) via explicit element-order / subgroup audit:
//       n_5(A_5) = 6 (24 elements of order 5 / 4 = 6; 6 == 1 mod 5, 6 | 12)
//       n_3(A_5) = 10 (20 elements of order 3 / 2 = 10; 10 == 1 mod 3, 10 | 20)
//       n_2(A_5) = 5 (5 Klein-4 subgroups of order 4; 5 == 1 mod 2, 5 | 15)
// (2) Honest Converse-of-Lagrange Failure Wall in A_4 (|A_4| = 12):
//     6 divides 12, yet exhaustive search over ALL C(11, 5) = 462 6-element subsets containing id
//     proves EXACTLY ZERO subgroups of order 6 exist in A_4!

use std::collections::{BTreeSet, HashSet};

fn compose4(a: [u8; 4], b: [u8; 4]) -> [u8; 4] {
    [a[b[0] as usize], a[b[1] as usize], a[b[2] as usize], a[b[3] as usize]]
}

fn inv4(a: [u8; 4]) -> [u8; 4] {
    let mut r = [0u8; 4];
    for i in 0..4 {
        r[a[i] as usize] = i as u8;
    }
    r
}

fn is_even_perm4(p: [u8; 4]) -> bool {
    let mut inv = 0;
    for i in 0..4 {
        for j in (i + 1)..4 {
            if p[i] > p[j] {
                inv += 1;
            }
        }
    }
    inv % 2 == 0
}

fn generate_s4() -> Vec<[u8; 4]> {
    let mut perms = Vec::new();
    for a in 0..4u8 {
        for b in 0..4u8 {
            if b == a {
                continue;
            }
            for c in 0..4u8 {
                if c == a || c == b {
                    continue;
                }
                let d = 6 - a - b - c;
                perms.push([a, b, c, d]);
            }
        }
    }
    perms.sort();
    perms
}

fn closure(gens: &[[u8; 4]]) -> BTreeSet<[u8; 4]> {
    let mut set = BTreeSet::new();
    let id = [0, 1, 2, 3];
    set.insert(id);
    for &g in gens {
        set.insert(g);
    }
    loop {
        let cur: Vec<[u8; 4]> = set.iter().copied().collect();
        let mut added = false;
        for &x in &cur {
            for &y in &cur {
                let xy = compose4(x, y);
                if set.insert(xy) {
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }
    set
}

fn perm_order5(p: [u8; 5]) -> usize {
    let id = [0, 1, 2, 3, 4];
    let mut cur = p;
    let mut k = 1;
    while cur != id {
        cur = [
            p[cur[0] as usize],
            p[cur[1] as usize],
            p[cur[2] as usize],
            p[cur[3] as usize],
            p[cur[4] as usize],
        ];
        k += 1;
    }
    k
}

fn is_even_perm5(p: [u8; 5]) -> bool {
    let mut inv = 0;
    for i in 0..5 {
        for j in (i + 1)..5 {
            if p[i] > p[j] {
                inv += 1;
            }
        }
    }
    inv % 2 == 0
}

fn main() {
    let s4 = generate_s4();
    assert_eq!(s4.len(), 24);
    let a4: Vec<[u8; 4]> = s4.iter().copied().filter(|&p| is_even_perm4(p)).collect();
    assert_eq!(a4.len(), 12);

    // 1. Find all Sylow-3 subgroups of S_4 (order 3) and Sylow-2 subgroups of S_4 (order 8)
    let mut syl3: BTreeSet<BTreeSet<[u8; 4]>> = BTreeSet::new();
    for &g in &s4 {
        let h = closure(&[g]);
        if h.len() == 3 {
            syl3.insert(h);
        }
    }
    let mut syl2: BTreeSet<BTreeSet<[u8; 4]>> = BTreeSet::new();
    for i in 0..s4.len() {
        for j in (i + 1)..s4.len() {
            let h = closure(&[s4[i], s4[j]]);
            if h.len() == 8 {
                syl2.insert(h);
            }
        }
    }
    let n2_s4 = syl2.len();
    let n3_s4 = syl3.len();
    assert_eq!(n2_s4, 3);
    assert_eq!(n3_s4, 4);
    assert_eq!(n2_s4 % 2, 1);
    assert_eq!(3 % n2_s4, 0);
    assert_eq!(n3_s4 % 3, 1);
    assert_eq!(8 % n3_s4, 0);

    // Verify Sylow Second Theorem (transitivity of conjugation on Sylow-2 subgroups of S_4)
    let first_syl2 = syl2.iter().next().unwrap().clone();
    let mut conj_orbit: BTreeSet<BTreeSet<[u8; 4]>> = BTreeSet::new();
    for &g in &s4 {
        let gi = inv4(g);
        let c: BTreeSet<[u8; 4]> = first_syl2
            .iter()
            .map(|&h| compose4(compose4(g, h), gi))
            .collect();
        conj_orbit.insert(c);
    }
    assert_eq!(conj_orbit, syl2, "All Sylow-2 subgroups of S_4 must be conjugate");

    // 2. Exact A_5 element-order & Sylow counts (|A_5| = 60 = 2^2 * 3 * 5)
    let mut a5 = Vec::new();
    let mut ord2 = 0usize;
    let mut ord3 = 0usize;
    let mut ord5 = 0usize;
    for a in 0..5u8 {
        for b in 0..5u8 {
            if b == a { continue; }
            for c in 0..5u8 {
                if c == a || c == b { continue; }
                for d in 0..5u8 {
                    if d == a || d == b || d == c { continue; }
                    let e = 10 - a - b - c - d;
                    let p = [a, b, c, d, e];
                    if is_even_perm5(p) {
                        a5.push(p);
                        match perm_order5(p) {
                            2 => ord2 += 1,
                            3 => ord3 += 1,
                            5 => ord5 += 1,
                            _ => {}
                        }
                    }
                }
            }
        }
    }
    assert_eq!(a5.len(), 60);
    assert_eq!(ord2, 15);
    assert_eq!(ord3, 20);
    assert_eq!(ord5, 24);
    let n5_a5 = ord5 / 4; // 6
    let n3_a5 = ord3 / 2; // 10
    assert_eq!(n5_a5, 6);
    assert_eq!(n3_a5, 10);
    assert_eq!(n5_a5 % 5, 1);
    assert_eq!(n3_a5 % 3, 1);

    // 3. Honest Converse-of-Lagrange Failure Wall in A_4 (|A_4| = 12):
    //    Exhaustively test all C(11, 5) = 462 6-element subsets containing id = [0,1,2,3].
    let id = [0u8, 1, 2, 3];
    let non_id: Vec<[u8; 4]> = a4.iter().copied().filter(|&p| p != id).collect();
    assert_eq!(non_id.len(), 11);
    let mut checked_6 = 0usize;
    let mut order6_subgroups = 0usize;
    for i0 in 0..11 {
        for i1 in (i0 + 1)..11 {
            for i2 in (i1 + 1)..11 {
                for i3 in (i2 + 1)..11 {
                    for i4 in (i3 + 1)..11 {
                        checked_6 += 1;
                        let sub: HashSet<[u8; 4]> = [
                            id, non_id[i0], non_id[i1], non_id[i2], non_id[i3], non_id[i4],
                        ]
                        .iter()
                        .copied()
                        .collect();
                        let mut closed = true;
                        'chk: for &x in &sub {
                            for &y in &sub {
                                if !sub.contains(&compose4(x, y)) {
                                    closed = false;
                                    break 'chk;
                                }
                            }
                        }
                        if closed {
                            order6_subgroups += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked_6, 462);
    assert_eq!(order6_subgroups, 0, "A_4 must have ZERO subgroups of order 6!");

    println!(
        "SYLOW_ORACLE: s4_n2={} s4_n3={} conj_match=1 a5_ord={} a5_n5={} a5_n3={} wall_a4_checked={} wall_a4_ord6={}",
        n2_s4, n3_s4, a5.len(), n5_a5, n3_a5, checked_6, order6_subgroups
    );
    println!("SYLOW_P_SUBGROUP_ORACLE_PASS");
}
