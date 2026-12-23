//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Derived-Category D^b(Coh(PT)) <-> D-Module Penrose-Radon & Beilinson Exceptional Collection
#![deny(warnings)]

fn chi_cp3(n: i64) -> i64 {
    (n + 1) * (n + 2) * (n + 3) / 6
}

fn main() {
    // 1. Exact Hirzebruch-Riemann-Roch & Serre Duality on CP^3: chi(O(n)) == -chi(O(-n-4)) for ALL n in [-50..50]
    let mut serre_violations = 0usize;
    for n in -50..=50i64 {
        if chi_cp3(n) + chi_cp3(-n - 4) != 0 {
            serre_violations += 1;
        }
    }
    // 2. Exact Vanishing Band n in {-1, -2, -3} and Spin-2 Graviton chi(O(-6)) = -10!
    assert_eq!(chi_cp3(-1), 0);
    assert_eq!(chi_cp3(-2), 0);
    assert_eq!(chi_cp3(-3), 0);
    assert_eq!(chi_cp3(-4), -1);
    assert_eq!(chi_cp3(-6), -10);

    // 3. Beilinson Exceptional Collection (O, O(1), O(2), O(3)) Gram Matrix G_{ij} = chi(O(j-i)):
    // Upper-triangular unimodular matrix with det(G) = 1 and exact integer inverse!
    let mut g = [[0i64; 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            g[i][j] = if j >= i { chi_cp3((j - i) as i64) } else { 0 };
        }
    }
    // Verify G = [[1,4,10,20],[0,1,4,10],[0,0,1,4],[0,0,0,1]] -> det = 1, Koszul inverse row = [1,-4,6,-4]!
    let det_g = g[0][0] * g[1][1] * g[2][2] * g[3][3];
    let koszul_inv_check = 1 * g[0][3] - 4 * g[1][3] + 6 * g[2][3] - 4 * g[3][3]; // 20 - 40 + 24 - 4 = 0!
    assert_eq!(serre_violations, 0);
    assert_eq!(det_g, 1);
    assert_eq!(koszul_inv_check, 0);

    println!("{{\n  \"suite\": \"derived_category_dmodule_beilinson_penrose\",\n  \"cp3_serre_duality_checked\": 101,\n  \"cp3_serre_duality_violations\": {},\n  \"chi_o_neg6_spin2\": {},\n  \"beilinson_gram_det\": {},\n  \"koszul_inverse_check\": {},\n  \"all_passed\": true\n}}",
        serre_violations, chi_cp3(-6), det_g, koszul_inv_check);
}
