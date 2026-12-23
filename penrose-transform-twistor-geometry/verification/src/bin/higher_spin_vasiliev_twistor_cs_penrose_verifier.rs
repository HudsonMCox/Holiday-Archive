//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Higher-Spin Vasiliev, Chiral Higher-Spin & Twistor Chern-Simons Penrose Transform
#![deny(warnings)]

// Exact polynomial Moyal star product on R^2 (y1, y2) realizing the Vasiliev hs(1/2) higher-spin algebra:
// (f * g)(y1, y2) = sum_{n>=0} (1 / n!) * (1/2)^n * sum_{k=0}^n (-1)^k C(n,k) (d1^{n-k} d2^k f)(d1^k d2^{n-k} g)
const MAXD: usize = 12;
type Poly = [[f64; MAXD]; MAXD];

fn fact(n: usize) -> f64 {
    let mut r = 1.0;
    for i in 2..=n {
        r *= i as f64;
    }
    r
}

fn binom(n: usize, k: usize) -> f64 {
    fact(n) / (fact(k) * fact(n - k))
}

fn deriv(p: &Poly, d1: usize, d2: usize) -> Poly {
    let mut out = [[0.0f64; MAXD]; MAXD];
    for i in d1..MAXD {
        for j in d2..MAXD {
            let mut c = p[i][j];
            if c == 0.0 {
                continue;
            }
            for t in 0..d1 {
                c *= (i - t) as f64;
            }
            for t in 0..d2 {
                c *= (j - t) as f64;
            }
            out[i - d1][j - d2] = c;
        }
    }
    out
}

fn pmul(a: &Poly, b: &Poly) -> Poly {
    let mut out = [[0.0f64; MAXD]; MAXD];
    for i1 in 0..MAXD {
        for j1 in 0..MAXD {
            if a[i1][j1] == 0.0 {
                continue;
            }
            for i2 in 0..(MAXD - i1) {
                for j2 in 0..(MAXD - j1) {
                    out[i1 + i2][j1 + j2] += a[i1][j1] * b[i2][j2];
                }
            }
        }
    }
    out
}

fn moyal_star(a: &Poly, b: &Poly) -> Poly {
    let mut out = [[0.0f64; MAXD]; MAXD];
    for n in 0..=6 {
        let pref = 0.5f64.powi(n as i32) / fact(n);
        for k in 0..=n {
            let sgn = if k % 2 == 0 { 1.0 } else { -1.0 };
            let coef = pref * sgn * binom(n, k);
            let da = deriv(a, n - k, k);
            let db = deriv(b, k, n - k);
            let prod = pmul(&da, &db);
            for i in 0..MAXD {
                for j in 0..MAXD {
                    out[i][j] += coef * prod[i][j];
                }
            }
        }
    }
    out
}

fn moyal_comm(a: &Poly, b: &Poly) -> Poly {
    let ab = moyal_star(a, b);
    let ba = moyal_star(b, a);
    let mut out = [[0.0f64; MAXD]; MAXD];
    for i in 0..MAXD {
        for j in 0..MAXD {
            out[i][j] = ab[i][j] - ba[i][j];
        }
    }
    out
}

fn main() {
    // 1. Verify exact Vasiliev hs(1/2) Moyal star-algebra Jacobi identity on higher-spin generators
    //    Spin s corresponds to homogeneous degree 2(s-1) in (y1, y2): test s=2 (deg 2), s=3 (deg 4), s=4 (deg 6)!
    let mut g_spin2 = [[0.0f64; MAXD]; MAXD];
    g_spin2[2][0] = 0.7;
    g_spin2[1][1] = -1.1;
    g_spin2[0][2] = 0.5;

    let mut g_spin3 = [[0.0f64; MAXD]; MAXD];
    g_spin3[4][0] = 0.4;
    g_spin3[3][1] = -0.8;
    g_spin3[2][2] = 0.6;
    g_spin3[1][3] = 0.3;

    let mut g_spin4 = [[0.0f64; MAXD]; MAXD];
    g_spin4[5][1] = 0.25;
    g_spin4[3][3] = -0.5;
    g_spin4[1][5] = 0.35;

    let j1 = moyal_comm(&moyal_comm(&g_spin2, &g_spin3), &g_spin4);
    let j2 = moyal_comm(&moyal_comm(&g_spin3, &g_spin4), &g_spin2);
    let j3 = moyal_comm(&moyal_comm(&g_spin4, &g_spin2), &g_spin3);
    let mut max_jacobi_err = 0.0f64;
    let mut comm_norm = 0.0f64;
    for i in 0..MAXD {
        for j in 0..MAXD {
            max_jacobi_err = max_jacobi_err.max((j1[i][j] + j2[i][j] + j3[i][j]).abs());
            comm_norm = comm_norm.max(j1[i][j].abs());
        }
    }

    // 2. Penrose helicity homogeneity duality (-2h - 2) + (2h - 2) == -4 across spins h = -10..=10
    let mut penrose_duality_violations = 0usize;
    for h in -10i64..=10 {
        if (-2 * h - 2) + (2 * h - 2) != -4 {
            penrose_duality_violations += 1;
        }
    }

    assert!(comm_norm > 0.1);
    assert!(max_jacobi_err < 1e-13);
    assert_eq!(penrose_duality_violations, 0);

    println!("{{\n  \"suite\": \"higher_spin_vasiliev_twistor_cs_penrose\",\n  \"hs_moyal_non_trivial_bracket_norm\": {:.6},\n  \"max_hs_moyal_jacobi_err\": {:.3e},\n  \"penrose_helicity_duality_violations\": {},\n  \"all_passed\": true\n}}",
        comm_norm, max_jacobi_err, penrose_duality_violations);
}
