// Pure-Rust exact numerical oracle for Wave-15 Batch 2 (Suite 170):
// Turing Diffusion-Driven Instability (Schnakenberg Morphogenesis) & Equal-Diffusion Stability Wall
// Zero external crates; compiles with `rustc -O`.

fn max_real_eig_2x2(a: f64, b: f64, c: f64, d: f64) -> f64 {
    let tr = a + d;
    let det = a * d - b * c;
    let disc = tr * tr - 4.0 * det;
    if disc >= 0.0 {
        0.5 * (tr + disc.sqrt())
    } else {
        0.5 * tr
    }
}

fn main() {
    // 1. Schnakenberg reaction-diffusion system:
    // u_t = a - u + u^2 v + D_u u_xx,   v_t = b - u^2 v + D_v v_xx
    // Choose a = 0.1, b = 0.9 => unique homogeneous steady state:
    // u* = a + b = 1.0,  v* = b / (a + b)^2 = 0.9
    // Reaction Jacobian at (u*, v*) = (1.0, 0.9):
    // J = [[2 u* v* - 1, u*^2], [-2 u* v*, -u*^2]] = [[0.8, 1.0], [-1.8, -1.0]]
    // tr(J) = 0.8 - 1.0 = -0.2 < 0, det(J) = -0.8 + 1.8 = +1.0 > 0 => HOMOGENEOUS ODE IS STRICTLY STABLE!
    let j11 = 0.8_f64;
    let j12 = 1.0_f64;
    let j21 = -1.8_f64;
    let j22 = -1.0_f64;
    let tr_j = j11 + j22; // -0.2
    let det_j = j11 * j22 - j12 * j21; // +1.0
    let ode_max_re = max_real_eig_2x2(j11, j12, j21, j22); // -0.1 < 0

    // 2. Turing dispersion relation with differential diffusion D_u = 1.0, D_v = 30.0:
    // J(q) = J - q * diag(D_u, D_v) where q = k^2 >= 0
    // det(J(q)) = D_u D_v q^2 - (D_v j11 + D_u j22) q + det(J) = 30 q^2 - 23 q + 1
    // Minimum of det(J(q)) at q* = 23 / 60 = 0.38333333:
    // det(J(q*)) = 1 - 23^2 / 120 = 1 - 529 / 120 = -409 / 120 = -3.40833333 < 0 => TURING INSTABILITY!
    let du = 1.0_f64;
    let dv = 30.0_f64;
    let q_star = (dv * j11 + du * j22) / (2.0 * du * dv); // 23/60
    let det_q_star = du * dv * q_star * q_star - (dv * j11 + du * j22) * q_star + det_j;
    let turing_growth = max_real_eig_2x2(j11 - du * q_star, j12, j21, j22 - dv * q_star);

    // Critical diffusion ratio d_c where (d_c j11 + j22)^2 = 4 d_c det(J):
    // 0.64 d^2 - 5.6 d + 1 = 0 => d_c = (5.6 + sqrt(31.36 - 2.56)) / 1.28 = (5.6 + sqrt(28.8)) / 1.28 ~ 8.567627
    let d_crit = (5.6_f64 + (5.6_f64 * 5.6 - 4.0 * 0.64).sqrt()) / 1.28;

    // 3. Honest Failure Wall: Equal Diffusion D_u = D_v = 1.0 can NEVER trigger Turing instability!
    // For ALL q = k^2 >= 0, eigenvalues of J - q I are simply lambda(J) - q, so Re(lambda(q)) <= -0.1 - q < 0!
    let mut eq_max_re = f64::NEG_INFINITY;
    for iq in 0..=1000 {
        let q = (iq as f64) * 0.01;
        let re = max_real_eig_2x2(j11 - q, j12, j21, j22 - q);
        if re > eq_max_re {
            eq_max_re = re;
        }
    }

    assert!((tr_j + 0.2).abs() < 1e-15);
    assert!((det_j - 1.0).abs() < 1e-15);
    assert!((ode_max_re + 0.1).abs() < 1e-15);
    assert!((det_q_star + 409.0 / 120.0).abs() < 1e-14);
    assert!(turing_growth > 0.25, "Turing growth rate too small: {}", turing_growth);
    assert!((eq_max_re + 0.1).abs() < 1e-15, "Equal diffusion wall failed: {}", eq_max_re);

    println!(
        "TURING_GRAY_SCOTT_DIFFUSION_ORACLE PASS | tr_j={:.4} det_j={:.4} ode_max_re={:.4} d_crit={:.6} q_star={:.6} det_q_star={:.6} turing_growth={:.6} | WALL_EQUAL_DIFFUSION eq_max_re={:.4}",
        tr_j, det_j, ode_max_re, d_crit, q_star, det_q_star, turing_growth, eq_max_re
    );
}
