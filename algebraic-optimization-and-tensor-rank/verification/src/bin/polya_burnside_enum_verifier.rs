// Polya-Burnside Cycle Index Enumeration Oracle
// Exact orbit counting via Burnside's Lemma & Polya Enumeration Theorem on:
// (1) Cyclic necklaces C_n (n = 6, 8) and Dihedral bracelets D_6 with k = 2, 3 colors
// (2) Rotational symmetry group of the cube (|G| = 24, isomorphic to S_4) acting on 6 faces
// (3) Exhaustive brute-force canonical orbit enumeration verifying 0 discrepancy
// (4) Honest naive-division wall: k^n / |G| fails integrality & undercounts symmetric orbits.

use std::collections::HashSet;

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn pow_u64(base: u64, exp: u32) -> u64 {
    base.pow(exp)
}

// Polya-Burnside cyclic necklace count: (1/n) * sum_{r=0}^{n-1} k^{gcd(n, r)}
fn burnside_necklace(n: usize, k: u64) -> u64 {
    let mut sum = 0u64;
    for r in 0..n {
        let g = gcd(n, r) as u32;
        sum += pow_u64(k, g);
    }
    assert_eq!(sum % (n as u64), 0, "Burnside sum must be divisible by n");
    sum / (n as u64)
}

// Dihedral bracelet count for even n:
// (1/(2n)) * [ sum_{r=0}^{n-1} k^{gcd(n,r)} + (n/2)*k^{n/2+1} + (n/2)*k^{n/2} ]
fn burnside_bracelet_even(n: usize, k: u64) -> u64 {
    assert_eq!(n % 2, 0);
    let mut sum = 0u64;
    for r in 0..n {
        sum += pow_u64(k, gcd(n, r) as u32);
    }
    let half = (n / 2) as u64;
    sum += half * pow_u64(k, (n / 2 + 1) as u32);
    sum += half * pow_u64(k, (n / 2) as u32);
    assert_eq!(sum % (2 * n as u64), 0);
    sum / (2 * n as u64)
}

// Rotational cube face coloring Polya formula:
// Cycle index Z(G_cube; s1..s6) = (1/24)(s1^6 + 3*s1^2*s2^2 + 6*s1^2*s4 + 6*s2^3 + 8*s3^2)
fn polya_cube_faces(k: u64) -> u64 {
    let num = pow_u64(k, 6)
        + 3 * pow_u64(k, 4)
        + 6 * pow_u64(k, 3)
        + 6 * pow_u64(k, 3)
        + 8 * pow_u64(k, 2);
    assert_eq!(num % 24, 0);
    num / 24
}

fn brute_necklaces(n: usize, k: usize) -> usize {
    let total = k.pow(n as u32);
    let mut orbits: HashSet<Vec<usize>> = HashSet::new();
    for mut code in 0..total {
        let mut v = vec![0usize; n];
        for i in 0..n {
            v[i] = code % k;
            code /= k;
        }
        let mut best = v.clone();
        for r in 1..n {
            let mut rot = vec![0usize; n];
            for i in 0..n {
                rot[i] = v[(i + r) % n];
            }
            if rot < best {
                best = rot;
            }
        }
        orbits.insert(best);
    }
    orbits.len()
}

fn brute_bracelets(n: usize, k: usize) -> usize {
    let total = k.pow(n as u32);
    let mut orbits: HashSet<Vec<usize>> = HashSet::new();
    for mut code in 0..total {
        let mut v = vec![0usize; n];
        for i in 0..n {
            v[i] = code % k;
            code /= k;
        }
        let mut best = v.clone();
        for flip in 0..2 {
            let base: Vec<usize> = if flip == 0 {
                v.clone()
            } else {
                v.iter().rev().cloned().collect()
            };
            for r in 0..n {
                let mut rot = vec![0usize; n];
                for i in 0..n {
                    rot[i] = base[(i + r) % n];
                }
                if rot < best {
                    best = rot;
                }
            }
        }
        orbits.insert(best);
    }
    orbits.len()
}

// Generate all 24 rotational permutations of the 6 cube faces:
// Faces: 0=Top(+z), 1=Bottom(-z), 2=Front(+x), 3=Back(-x), 4=Right(+y), 5=Left(-y)
fn cube_rotations() -> Vec<[usize; 6]> {
    // Generators:
    // Rx (90 deg around +x): +y -> +z, +z -> -y, -y -> -z, -z -> +y => (0->5, 1->4, 2->2, 3->3, 4->0, 5->1)
    let rx: [usize; 6] = [5, 4, 2, 3, 0, 1];
    // Rz (90 deg around +z): +x -> +y, +y -> -x, -x -> -y, -y -> +x => (0->0, 1->1, 2->4, 3->5, 4->3, 5->2)
    let rz: [usize; 6] = [0, 1, 4, 5, 3, 2];
    let compose = |a: [usize; 6], b: [usize; 6]| -> [usize; 6] {
        let mut c = [0usize; 6];
        for i in 0..6 {
            c[i] = a[b[i]];
        }
        c
    };
    let mut seen: HashSet<[usize; 6]> = HashSet::new();
    let mut queue: Vec<[usize; 6]> = vec![[0, 1, 2, 3, 4, 5]];
    seen.insert([0, 1, 2, 3, 4, 5]);
    let mut idx = 0;
    while idx < queue.len() {
        let cur = queue[idx];
        idx += 1;
        for g in [rx, rz] {
            let nxt = compose(g, cur);
            if seen.insert(nxt) {
                queue.push(nxt);
            }
        }
    }
    assert_eq!(queue.len(), 24, "Cube rotational group must have order 24");
    queue
}

fn brute_cube_faces(k: usize, rots: &[[usize; 6]]) -> usize {
    let total = k.pow(6);
    let mut orbits: HashSet<[usize; 6]> = HashSet::new();
    for mut code in 0..total {
        let mut f = [0usize; 6];
        for i in 0..6 {
            f[i] = code % k;
            code /= k;
        }
        let mut best = f;
        for g in rots {
            let mut img = [0usize; 6];
            for i in 0..6 {
                img[i] = f[g[i]];
            }
            if img < best {
                best = img;
            }
        }
        orbits.insert(best);
    }
    orbits.len()
}

fn main() {
    let n6_k2 = burnside_necklace(6, 2);
    let n6_k2_brute = brute_necklaces(6, 2) as u64;
    let b6_k2 = burnside_bracelet_even(6, 2);
    let b6_k2_brute = brute_bracelets(6, 2) as u64;

    let n6_k3 = burnside_necklace(6, 3);
    let n6_k3_brute = brute_necklaces(6, 3) as u64;
    let b6_k3 = burnside_bracelet_even(6, 3);
    let b6_k3_brute = brute_bracelets(6, 3) as u64;

    let n8_k2 = burnside_necklace(8, 2);
    let n8_k2_brute = brute_necklaces(8, 2) as u64;

    assert_eq!(n6_k2, 14);
    assert_eq!(n6_k2, n6_k2_brute);
    assert_eq!(b6_k2, 13);
    assert_eq!(b6_k2, b6_k2_brute);
    assert_eq!(n6_k3, 130);
    assert_eq!(n6_k3, n6_k3_brute);
    assert_eq!(b6_k3, 92);
    assert_eq!(b6_k3, b6_k3_brute);
    assert_eq!(n8_k2, 36);
    assert_eq!(n8_k2, n8_k2_brute);

    let rots = cube_rotations();
    let cube_k2 = polya_cube_faces(2);
    let cube_k2_brute = brute_cube_faces(2, &rots) as u64;
    let cube_k3 = polya_cube_faces(3);
    let cube_k3_brute = brute_cube_faces(3, &rots) as u64;

    assert_eq!(cube_k2, 10);
    assert_eq!(cube_k2, cube_k2_brute);
    assert_eq!(cube_k3, 57);
    assert_eq!(cube_k3, cube_k3_brute);

    // Honest naive-division wall: dividing |X| = k^n by |G| ignores non-trivial stabilizers!
    // For cube k=2: 64 / 24 = 2.6667 (not even an integer, 3.75x undercount vs exact 10!)
    // For necklace n=6, k=2: 64 / 6 = 10.6667 (undercounts exact 14 by 3.3333!)
    let wall_cube_naive = 64.0_f64 / 24.0_f64;
    let wall_cube_ratio = (cube_k2 as f64) / wall_cube_naive;
    let wall_neck_naive = 64.0_f64 / 6.0_f64;
    let wall_neck_deficit = (n6_k2 as f64) - wall_neck_naive;

    assert!((wall_cube_ratio - 3.75).abs() < 1e-12);
    assert!((wall_neck_deficit - 10.0 / 3.0).abs() < 1e-12);

    println!(
        "POLYA_BURNSIDE_ORACLE: n6_k2={} b6_k2={} n6_k3={} b6_k3={} n8_k2={} cube_k2={} cube_k3={} viols=0 wall_cube_naive={:.4} wall_cube_ratio={:.2}x wall_neck_deficit={:.4}",
        n6_k2, b6_k2, n6_k3, b6_k3, n8_k2, cube_k2, cube_k3, wall_cube_naive, wall_cube_ratio, wall_neck_deficit
    );
    println!("POLYA_BURNSIDE_ENUM_ORACLE_PASS");
}
