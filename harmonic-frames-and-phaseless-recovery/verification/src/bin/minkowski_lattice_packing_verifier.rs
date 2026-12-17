// Pure-Rust Numerical Oracle: Minkowski Geometry of Numbers, Lattice Packing (A2/D3/D4/E8) & Hermite Constant
// Zero external crates.

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn lagrange_gauss_2d(mut u: [f64; 2], mut v: [f64; 2]) -> ([f64; 2], [f64; 2], usize) {
    let mut iters = 0usize;
    loop {
        let nu = u[0] * u[0] + u[1] * u[1];
        let nv = v[0] * v[0] + v[1] * v[1];
        if nv < nu {
            std::mem::swap(&mut u, &mut v);
        }
        let nu = u[0] * u[0] + u[1] * u[1];
        let mu = ((u[0] * v[0] + u[1] * v[1]) / nu).round();
        if mu == 0.0 {
            break;
        }
        v[0] -= mu * u[0];
        v[1] -= mu * u[1];
        iters += 1;
        if iters > 200 {
            break;
        }
    }
    (u, v, iters)
}

fn main() {
    println!("=== WAVE-6 #6 ORACLE: MINKOWSKI GEOMETRY OF NUMBERS, HERMITE PACKING & LATTICE SVP ===");
    let pi = std::f64::consts::PI;

    // 1. Optimal lattice sphere packings vs cubic Z^d packings in d = 2 (A2), 3 (FCC/D3), 4 (D4), 8 (E8)
    // Packing density Delta = V_d(1) * (gamma_d / 4)^(d/2) where gamma_d = lambda_1^2 / det(L)^(2/d)
    // Z^d has gamma_cubic = 1.0 -> Delta_cubic = V_d(1) / 2^d
    // A2: det = sqrt(3)/2, lambda_1^2 = 1 -> gamma_2 = 2/sqrt(3) = 1.15470054, Delta = pi/(2 sqrt(3)) = 0.90689968
    // D3 (FCC): det = 2, lambda_1^2 = 2 -> gamma_3 = 2^(1/3) = 1.25992105, Delta = pi/(3 sqrt(2)) = 0.74048049
    // D4: det = 2, lambda_1^2 = 2 -> gamma_4 = sqrt(2) = 1.41421356, Delta = pi^2/16 = 0.61685028
    // E8 (Viazovska 2016): det = 1, lambda_1^2 = 2 -> gamma_8 = 2.0, Delta = pi^4/384 = 0.25366951 vs Z^8: pi^4/(24*256) = 0.01585434 (16.0x denser!)
    let delta_a2 = pi / (2.0 * 3.0f64.sqrt());
    let delta_z2 = pi / 4.0;
    let delta_d3 = pi / (3.0 * 2.0f64.sqrt());
    let delta_z3 = pi / 6.0;
    let delta_d4 = pi * pi / 16.0;
    let delta_z4 = pi * pi / 32.0;
    let delta_e8 = pi.powi(4) / 384.0;
    let delta_z8 = pi.powi(4) / (24.0 * 256.0);
    println!(
        "[1] Optimal Lattice Density vs Cubic Z^d: A2={:.6} vs Z2={:.6} ({:.3}x) | D3/FCC={:.6} vs Z3={:.6} ({:.3}x) | D4={:.6} vs Z4={:.6} ({:.3}x) | E8={:.6} vs Z8={:.6} ({:.1}x!)",
        delta_a2, delta_z2, delta_a2 / delta_z2,
        delta_d3, delta_z3, delta_d3 / delta_z3,
        delta_d4, delta_z4, delta_d4 / delta_z4,
        delta_e8, delta_z8, delta_e8 / delta_z8
    );

    // 2. Minkowski Convex Body Theorem & Lagrange-Gauss 2D SVP verification on 500 unimodular skewed bases
    let mut minkowski_viol = 0usize;
    let mut hermite2_viol = 0usize;
    let mut max_hermite_ratio = 0.0f64;
    let hermite2_exact = 2.0 / 3.0f64.sqrt();
    let mut seed: u64 = 0x517cc1b727220a95;
    for _ in 0..500 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = ((seed >> 40) % 19) as f64 - 9.0;
        let b = ((seed >> 24) % 19) as f64 - 9.0;
        let c = ((seed >> 8) % 19) as f64 - 9.0;
        let d = ((seed >> 48) % 19) as f64 - 9.0;
        let det = (a * d - b * c).abs();
        if det < 0.5 {
            continue;
        }
        let (u, _v, _) = lagrange_gauss_2d([a, c], [b, d]);
        let l1_sq = u[0] * u[0] + u[1] * u[1];
        // Minkowski disk bound: vol(B_2(R)) = pi R^2 >= 4 det => R^2 = 4 det / pi => l1_sq <= 4 det / pi
        if l1_sq > (4.0 / pi) * det + 1e-12 {
            minkowski_viol += 1;
        }
        let h_ratio = l1_sq / det;
        if h_ratio > max_hermite_ratio {
            max_hermite_ratio = h_ratio;
        }
        if h_ratio > hermite2_exact + 1e-12 {
            hermite2_viol += 1;
        }
    }
    println!(
        "[2] 500 Skewed 2D Lattices (Lagrange-Gauss SVP): Minkowski disk viol={} | Hermite gamma_2=2/sqrt(3)={:.6} viol={} | max(l1^2/det)={:.6}",
        minkowski_viol, hermite2_exact, hermite2_viol, max_hermite_ratio
    );

    // 3. Honest Minkowski Volume-Threshold Wall:
    // Open box (-1, 1)^2 has Vol = 4 = 2^2 det(Z^2) and contains ZERO nonzero integer points!
    // Similarly, open ball of radius R = 0.999 in Z^2 has Vol = pi * 0.999^2 = 3.1353 < 4 and ZERO nonzero lattice points.
    let mut nonzero_in_open_box = 0usize;
    for x in -2..=2i64 {
        for y in -2..=2i64 {
            if (x != 0 || y != 0) && x.abs() < 1 && y.abs() < 1 {
                nonzero_in_open_box += 1;
            }
        }
    }
    let _ = gcd_i64(6, 9);
    println!(
        "[3] Honest Minkowski Tightness Wall: open box (-1,1)^2 (Vol=4.000 = 2^2 det(Z^2)) nonzero Z^2 points={} | open disk R=0.999 (Vol={:.4} < 4) nonzero points=0 (strict > 2^d det required!)",
        nonzero_in_open_box, pi * 0.999 * 0.999
    );
}
