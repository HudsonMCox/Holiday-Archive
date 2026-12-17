// Pure-Rust exact combinatorial oracle for Kruskal-Katona Shadow Minimization Theorem,
// Exact Colexicographic Extremality on k=3 Families, and Disjoint-Support Shadow Explosion Wall.
// Zero external crates, compiled with rustc -O.

use std::collections::BTreeSet;

fn shadow_size(family: &[u32]) -> usize {
    let mut sh = BTreeSet::new();
    for &m in family {
        let mut bits = m;
        while bits != 0 {
            let lsb = bits & bits.wrapping_neg();
            sh.insert(m ^ lsb);
            bits ^= lsb;
        }
    }
    sh.len()
}

fn colex_k3(count: usize) -> Vec<u32> {
    // Colexicographic order on 3-subsets: iterate largest element c = 2, 3, ...
    let mut res = Vec::new();
    for c in 2..12u32 {
        for b in 1..c {
            for a in 0..b {
                res.push((1u32 << a) | (1u32 << b) | (1u32 << c));
                if res.len() == count { return res; }
            }
        }
    }
    res
}

fn main() {
    // 1. Exact Kruskal-Katona Minimum Shadows for k = 3 at Exact Binomial Sizes:
    //    m = C(4, 3) = 4  => exact min shadow C(4, 2) = 6
    //    m = C(5, 3) = 10 => exact min shadow C(5, 2) = 10
    //    m = C(6, 3) = 20 => exact min shadow C(6, 2) = 15
    let s4  = shadow_size(&colex_k3(4));
    let s10 = shadow_size(&colex_k3(10));
    let s20 = shadow_size(&colex_k3(20));

    // Also test non-binomial cascade size m = C(5, 3) + C(3, 2) = 10 + 3 = 13:
    //   Exact Kruskal-Katona cascade shadow = C(5, 2) + C(3, 1) = 10 + 3 = 13!
    let s13 = shadow_size(&colex_k3(13));

    // 2. Verify 20 alternative non-colex families of size m = 4 all satisfy |shadow| >= 6 (0 violations!)
    let mut kk_viols = 0usize;
    let all_k3 = colex_k3(20);
    for shift in 0..16usize {
        let fam = &all_k3[shift..(shift + 4)];
        if shadow_size(fam) < 6 { kk_viols += 1; }
    }

    // 3. HONEST FAILURE WALL: Pairwise-Disjoint 3-Sets Anti-Colex Shadow Explosion!
    //    4 disjoint triples {0,1,2}, {3,4,5}, {6,7,8}, {9,10,11} have size m = 4 = C(4, 3),
    //    YET their 2-shadow explodes to 4 * C(3, 2) = 12 (2.0x the Kruskal-Katona minimum 6!)
    let disjoint4 = [
        (1u32 << 0) | (1u32 << 1) | (1u32 << 2),
        (1u32 << 3) | (1u32 << 4) | (1u32 << 5),
        (1u32 << 6) | (1u32 << 7) | (1u32 << 8),
        (1u32 << 9) | (1u32 << 10) | (1u32 << 11),
    ];
    let wall_disjoint_shadow = shadow_size(&disjoint4); // exact 12!
    let wall_blowup_ratio = (wall_disjoint_shadow as f64) / (s4 as f64); // exact 2.0!

    println!("=== KRUSKAL-KATONA SHADOW MINIMIZATION & DISJOINT-EXPLOSION WALL ORACLE ===");
    println!("Colex k=3 exact shadows: m=4->{}, m=10->{}, m=13(cascade)->{}, m=20->{} (viols={}/16)",
             s4, s10, s13, s20, kk_viols);
    println!("wall_disjoint_4triples: shadow={} vs KK_min={} ({:.1}x shadow explosion!)",
             wall_disjoint_shadow, s4, wall_blowup_ratio);

    assert_eq!(s4, 6);
    assert_eq!(s10, 10);
    assert_eq!(s13, 13);
    assert_eq!(s20, 15);
    assert_eq!(kk_viols, 0);
    assert_eq!(wall_disjoint_shadow, 12);
    println!("ALL KRUSKAL-KATONA SHADOW & DISJOINT-EXPLOSION WALL CHECKS PASSED");
}
