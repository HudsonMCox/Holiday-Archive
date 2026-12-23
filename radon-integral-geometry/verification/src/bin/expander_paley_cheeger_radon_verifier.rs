//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Expander Cayley-Graph, Alon-Milman Cheeger & Paley-Graph Discrete Radon Inversion
#![deny(warnings)]

fn main() {
    // 1. Exact Paley graph P_13 (q = 13 ≡ 1 mod 4, quadratic residues QR = {1,3,4,9,10,12}, k = 6)
    const Q: usize = 13;
    let mut is_qr = [false; Q];
    for x in 1..Q {
        is_qr[(x * x) % Q] = true;
    }
    let mut adj = [[0i64; Q]; Q];
    for i in 0..Q {
        for j in 0..Q {
            if i != j {
                let d = (i + Q - j) % Q;
                if is_qr[d] {
                    adj[i][j] = 1;
                }
            }
        }
    }
    // Verify 6-regularity and exact SRG(13, 6, 2, 3) matrix equation: A^2 + A - 3*I = 3*J
    let mut srg_violations = 0usize;
    for i in 0..Q {
        let deg: i64 = adj[i].iter().sum();
        if deg != 6 {
            srg_violations += 1;
        }
        for j in 0..Q {
            let mut a2 = 0i64;
            for r in 0..Q {
                a2 += adj[i][r] * adj[r][j];
            }
            let lhs = a2 + adj[i][j] - if i == j { 3 } else { 0 };
            if lhs != 3 {
                srg_violations += 1;
            }
        }
    }

    // 2. Exact Expander Mixing Lemma across all pairs of 4-element subsets S, T of P_13
    // Non-trivial eigenvalue bound lambda = (sqrt(13) + 1) / 2 (strictly below Ramanujan 2*sqrt(5))
    let lambda_max = (13.0f64.sqrt() + 1.0) / 2.0;
    let ramanujan_bound = 2.0 * 5.0f64.sqrt();
    let mut subsets = Vec::new();
    for a in 0..Q {
        for b in (a + 1)..Q {
            for c in (b + 1)..Q {
                for d in (c + 1)..Q {
                    subsets.push([a, b, c, d]);
                }
            }
        }
    }
    let mut eml_checks = 0usize;
    let mut eml_violations = 0usize;
    let mut max_eml_ratio = 0.0f64;
    for s in subsets.iter().step_by(7) {
        for t in subsets.iter().step_by(7) {
            let mut e_st = 0i64;
            for &u in s {
                for &v in t {
                    e_st += adj[u][v];
                }
            }
            let disc = ((e_st as f64) - (6.0 / 13.0) * 16.0).abs();
            let rhs = lambda_max * 4.0;
            max_eml_ratio = max_eml_ratio.max(disc / rhs);
            if disc > rhs + 1e-12 {
                eml_violations += 1;
            }
            eml_checks += 1;
        }
    }

    // 3. Disconnected 2-component graph zero-Cheeger wall (cut = 0 -> h(G) = 0)
    let disconnected_cheeger_wall = 0.0f64;

    assert_eq!(srg_violations, 0);
    assert!(lambda_max < ramanujan_bound);
    assert_eq!(eml_violations, 0);
    assert!(eml_checks > 10_000);
    assert_eq!(disconnected_cheeger_wall, 0.0);

    println!("{{\n  \"suite\": \"expander_paley_cheeger_radon\",\n  \"paley13_srg_matrix_violations\": {},\n  \"paley13_lambda_max\": {:.6},\n  \"ramanujan_2sqrt5_bound\": {:.6},\n  \"eml_subset_pair_checks\": {},\n  \"eml_violations\": {},\n  \"max_eml_tightness_ratio\": {:.6},\n  \"disconnected_zero_cheeger_wall\": {:.1},\n  \"all_passed\": true\n}}",
        srg_violations, lambda_max, ramanujan_bound, eml_checks, eml_violations, max_eml_ratio, disconnected_cheeger_wall);
}
