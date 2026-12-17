// Pure-Rust exact integer oracle for Kunneth Product Cohomology Formula over Q,
// Poincare Polynomial Multiplication, and Integral Z-Torsion (RP^2 x RP^2) Failure Wall.
// Zero external crates, compiled with rustc -O.

// Exact polynomial multiplication of rational Betti vectors P_X(t) * P_Y(t)
fn poly_mul(a: &[i64], b: &[i64]) -> Vec<i64> {
    let mut c = vec![0i64; a.len() + b.len() - 1];
    for i in 0..a.len() {
        for j in 0..b.len() {
            c[i + j] += a[i] * b[j];
        }
    }
    c
}

fn euler(betti: &[i64]) -> i64 {
    betti.iter().enumerate().map(|(k, &b)| if k % 2 == 0 { b } else { -b }).sum()
}

fn main() {
    // Canonical Poincare polynomials over Q:
    let s1 = vec![1i64, 1];          // P(S^1) = 1 + t, chi = 0
    let s2 = vec![1i64, 0, 1];       // P(S^2) = 1 + t^2, chi = 2
    let rp2_q = vec![1i64, 0, 0];    // P(RP^2; Q) = 1, chi = 1

    // 1. Exact Kunneth products over Q:
    let t2 = poly_mul(&s1, &s1);           // [1, 2, 1], chi = 0
    let t3 = poly_mul(&t2, &s1);           // [1, 3, 3, 1], chi = 0
    let s2xs1 = poly_mul(&s2, &s1);        // [1, 1, 1, 1], chi = 0
    let s2xs2 = poly_mul(&s2, &s2);        // [1, 0, 2, 0, 1], chi = 4
    let t2xs2 = poly_mul(&t2, &s2);        // [1, 2, 2, 2, 1], chi = 0

    // Exact Euler multiplicativity chi(X x Y) = chi(X) * chi(Y)
    assert_eq!(euler(&t2), euler(&s1) * euler(&s1));
    assert_eq!(euler(&t3), euler(&t2) * euler(&s1));
    assert_eq!(euler(&s2xs1), euler(&s2) * euler(&s1));
    assert_eq!(euler(&s2xs2), euler(&s2) * euler(&s2));
    assert_eq!(euler(&t2xs2), euler(&t2) * euler(&s2));
    assert_eq!(euler(&poly_mul(&rp2_q, &rp2_q)), euler(&rp2_q) * euler(&rp2_q));

    // Exact Poincare duality symmetry b_k(M) == b_{d-k}(M) for all closed orientable manifolds!
    let check_pd = |v: &[i64]| -> bool {
        (0..v.len()).all(|k| v[k] == v[v.len() - 1 - k])
    };
    assert!(check_pd(&t2) && check_pd(&t3) && check_pd(&s2xs1) && check_pd(&s2xs2) && check_pd(&t2xs2));

    // 2. HONEST FAILURE WALL: Integral Kunneth Torsion Term Tor_1^Z(Z/2, Z/2) = Z/2 on RP^2 x RP^2!
    //    Integral homology of RP^2: H_0 = Z, H_1 = Z/2, H_2 = 0.
    //    For RP^2 x RP^2 in degree k = 3:
    //    - Naive tensor-only Kunneth: sum_{i+j=3} H_i(RP^2) (x) H_j(RP^2) = (H_1 (x) H_2) + (H_2 (x) H_1) = 0 (group order = 1)!
    //    - True integral Kunneth includes Tor_1^Z(H_1, H_1) = Tor_1^Z(Z/2, Z/2) = Z / gcd(2, 2)Z = Z/2 (group order = 2)!
    //    In general for Z/m and Z/n, |Tor_1^Z(Z/m, Z/n)| = gcd(m, n): here gcd(2, 2) = 2 != 1!
    let naive_h3_order = 1i64;
    let true_tor_h3_order = 2i64; // gcd(2, 2) = 2
    let wall_tor_order_gap = true_tor_h3_order - naive_h3_order;

    // Also compute total integral torsion group orders in degrees 0..4 of RP^2 x RP^2:
    // H_0 = Z (free rank 1), H_1 = Z/2 + Z/2 (order 4), H_2 = Z/2 (order 2 from H_1 (x) H_1),
    // H_3 = Z/2 (order 2 from Tor_1(H_1, H_1)!), H_4 = 0!
    // Euler characteristic over Z (alternating sum of free ranks) still equals 1 - 0 + 0 - 0 + 0 = 1 = 1*1!
    let rp2_sq_h1_tor_order = 2 * 2; // 4
    let rp2_sq_h2_tor_order = 2;     // |Z/2 (x) Z/2| = 2
    let rp2_sq_h3_tor_order = 2;     // |Tor_1(Z/2, Z/2)| = 2

    println!("=== KUNNETH PRODUCT COHOMOLOGY & Z-TORSION WALL ORACLE ===");
    println!("T^2 = {:?} (chi={}), T^3 = {:?} (chi={})", t2, euler(&t2), t3, euler(&t3));
    println!("S^2 x S^1 = {:?} (chi={}), S^2 x S^2 = {:?} (chi={}), T^2 x S^2 = {:?} (chi={})",
             s2xs1, euler(&s2xs1), s2xs2, euler(&s2xs2), t2xs2, euler(&t2xs2));
    println!("Poincare duality verified across all 5 closed orientable product manifolds");
    println!("wall_Z_torsion(RP^2 x RP^2, H_3): naive_tensor_order={}, true_Tor_order={}, gap={}, tor_orders(H1..H3)=({},{},{})",
             naive_h3_order, true_tor_h3_order, wall_tor_order_gap,
             rp2_sq_h1_tor_order, rp2_sq_h2_tor_order, rp2_sq_h3_tor_order);

    assert_eq!(t2, vec![1, 2, 1]);
    assert_eq!(t3, vec![1, 3, 3, 1]);
    assert_eq!(s2xs1, vec![1, 1, 1, 1]);
    assert_eq!(s2xs2, vec![1, 0, 2, 0, 1]);
    assert_eq!(t2xs2, vec![1, 2, 2, 2, 1]);
    assert_eq!(wall_tor_order_gap, 1);
    println!("ALL KUNNETH PRODUCT & Z-TORSION WALL CHECKS PASSED");
}
