// Pure-Rust exact integer oracle for Wave-19 Batch 1 Suite 2:
// Riemann-Hurwitz Ramification Formula, Fermat Degree-Genus Law & Nodal Cubic Singularity Wall
// Zero external crates; exact i64 integer arithmetic.

fn riemann_hurwitz_genus(d: i64, g_y: i64, total_ram: i64) -> Option<i64> {
    // 2 g_X - 2 = d (2 g_Y - 2) + total_ram
    let rhs = d * (2 * g_y - 2) + total_ram + 2;
    if rhs % 2 == 0 && rhs >= 0 {
        Some(rhs / 2)
    } else {
        None
    }
}

fn main() {
    // 1. Hyperelliptic covers of P^1 (g_Y = 0, d = 2) with 2g + 2 simple branch points (e_P - 1 = 1 each)
    let mut hyp_ok = 0_i64;
    for g in 0..=8_i64 {
        let ram = 2 * g + 2;
        let g_x = riemann_hurwitz_genus(2, 0, ram).expect("Hyperelliptic cover must yield integer genus");
        assert_eq!(g_x, g, "Hyperelliptic genus mismatch at g={}", g);
        hyp_ok += 1;
    }

    // 2. Smooth Fermat curves x^n + y^n = z^n projected to P^1 (degree d = n, n branch points each of
    // ramification index e = n => total ramification R = n*(n-1) when n >= 1, wait:
    // Projecting (x:y:z) -> (x:z) has degree n, over the n roots of x^n = z^n there are n total-ramification
    // points with e = n, so R = n * (n - 1): 2g - 2 = -2n + n(n-1) = n^2 - 3n => g = (n-1)(n-2)/2!)
    let mut fermat_ok = 0_i64;
    for n in 1..=12_i64 {
        let ram = n * (n - 1);
        let g_rh = riemann_hurwitz_genus(n, 0, ram).expect("Fermat RH must be integer");
        let g_deg = (n - 1) * (n - 2) / 2;
        assert_eq!(g_rh, g_deg, "Fermat RH vs degree-genus mismatch at n={}", n);
        fermat_ok += 1;
    }

    // 3. Unramified etale covers of elliptic curves (g_Y = 1, R = 0):
    // 2 g_X - 2 = d * (2*1 - 2) + 0 = 0 => g_X = 1 for EVERY degree d >= 1!
    let mut elliptic_etale_ok = 0_i64;
    for d in 1..=10_i64 {
        let g_x = riemann_hurwitz_genus(d, 1, 0).unwrap();
        assert_eq!(g_x, 1, "Unramified cover of torus must have genus 1");
        elliptic_etale_ok += 1;
    }

    // 4. Honest Failure Wall A: Parity obstruction — odd total ramification R = 1 on P^1!
    // For d = 2, g_Y = 0, R = 1: 2 g_X - 2 = -4 + 1 = -3 (ODD! Impossible for any compact Riemann surface!)
    let wall_odd_ram = riemann_hurwitz_genus(2, 0, 1);
    assert!(wall_odd_ram.is_none(), "Wall A: odd ramification must be rejected");
    let wall_odd_rhs = 2 * (-2) + 1; // -3 (odd!)

    // 5. Honest Failure Wall B: Nodal plane cubic y^2 = x^2(x + 1)
    // Smooth degree-genus formula gives arithmetic genus p_a = (3-1)(3-2)/2 = 1,
    // but the ordinary double point at (0,0) has delta-invariant delta = 1,
    // so the normalization is P^1 (x = t^2 - 1, y = t(t^2 - 1)) with geometric genus p_g = p_a - delta = 0!
    let nodal_pa = (3 - 1) * (3 - 2) / 2; // 1
    let nodal_delta = 1_i64;
    let nodal_pg = nodal_pa - nodal_delta; // 0
    // Verify rational parameterization x(t) = t^2 - 1, y(t) = t(t^2 - 1) satisfies y^2 == x^2(x+1) exactly
    for t in -5..=5_i64 {
        let x = t * t - 1;
        let y = t * (t * t - 1);
        assert_eq!(y * y, x * x * (x + 1), "Nodal cubic rational parameterization failed");
    }

    println!("hyp_verified          = {}", hyp_ok);
    println!("fermat_verified       = {}", fermat_ok);
    println!("elliptic_etale_ok     = {}", elliptic_etale_ok);
    println!("fermat_n4_genus       = {}", (4 - 1) * (4 - 2) / 2);
    println!("fermat_n5_genus       = {}", (5 - 1) * (5 - 2) / 2);
    println!("wall_odd_ram_rhs      = {}", wall_odd_rhs);
    println!("wall_nodal_pa         = {}", nodal_pa);
    println!("wall_nodal_pg         = {}", nodal_pg);
    println!("wall_nodal_delta_gap  = {}", nodal_pa - nodal_pg);

    assert_eq!(hyp_ok, 9);
    assert_eq!(fermat_ok, 12);
    assert_eq!(elliptic_etale_ok, 10);
    assert_eq!(wall_odd_rhs, -3);
    assert_eq!(nodal_pa, 1);
    assert_eq!(nodal_pg, 0);
    println!("PASS: riemann_hurwitz_branching_oracle");
}
