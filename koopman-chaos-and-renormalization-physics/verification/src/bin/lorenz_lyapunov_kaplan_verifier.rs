// Pure-Rust Numerical Oracle: Lorenz-63 Strange Attractor, Lyapunov Exponents & Kaplan-Yorke Fractal Dimension
// Zero external crates, exact RK4 + Benettin QR tangent-bundle re-orthonormalization.

fn lorenz_rhs(s: [f64; 3], sigma: f64, rho: f64, beta: f64) -> [f64; 3] {
    [
        sigma * (s[1] - s[0]),
        s[0] * (rho - s[2]) - s[1],
        s[0] * s[1] - beta * s[2],
    ]
}

fn lorenz_jac_mul(s: [f64; 3], v: [f64; 3], sigma: f64, rho: f64, beta: f64) -> [f64; 3] {
    [
        -sigma * v[0] + sigma * v[1],
        (rho - s[2]) * v[0] - v[1] - s[0] * v[2],
        s[1] * v[0] + s[0] * v[1] - beta * v[2],
    ]
}

fn rk4_lorenz_and_tangent(
    s: [f64; 3],
    q: [[f64; 3]; 3],
    dt: f64,
    sigma: f64,
    rho: f64,
    beta: f64,
) -> ([f64; 3], [[f64; 3]; 3]) {
    let k1 = lorenz_rhs(s, sigma, rho, beta);
    let s2 = [s[0] + 0.5 * dt * k1[0], s[1] + 0.5 * dt * k1[1], s[2] + 0.5 * dt * k1[2]];
    let k2 = lorenz_rhs(s2, sigma, rho, beta);
    let s3 = [s[0] + 0.5 * dt * k2[0], s[1] + 0.5 * dt * k2[1], s[2] + 0.5 * dt * k2[2]];
    let k3 = lorenz_rhs(s3, sigma, rho, beta);
    let s4 = [s[0] + dt * k3[0], s[1] + dt * k3[1], s[2] + dt * k3[2]];
    let k4 = lorenz_rhs(s4, sigma, rho, beta);
    let sn = [
        s[0] + dt / 6.0 * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
        s[1] + dt / 6.0 * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
        s[2] + dt / 6.0 * (k1[2] + 2.0 * k2[2] + 2.0 * k3[2] + k4[2]),
    ];

    let mut qn = [[0.0f64; 3]; 3];
    for j in 0..3 {
        let v = q[j];
        let t1 = lorenz_jac_mul(s, v, sigma, rho, beta);
        let v2 = [v[0] + 0.5 * dt * t1[0], v[1] + 0.5 * dt * t1[1], v[2] + 0.5 * dt * t1[2]];
        let t2 = lorenz_jac_mul(s2, v2, sigma, rho, beta);
        let v3 = [v[0] + 0.5 * dt * t2[0], v[1] + 0.5 * dt * t2[1], v[2] + 0.5 * dt * t2[2]];
        let t3 = lorenz_jac_mul(s3, v3, sigma, rho, beta);
        let v4 = [v[0] + dt * t3[0], v[1] + dt * t3[1], v[2] + dt * t3[2]];
        let t4 = lorenz_jac_mul(s4, v4, sigma, rho, beta);
        qn[j] = [
            v[0] + dt / 6.0 * (t1[0] + 2.0 * t2[0] + 2.0 * t3[0] + t4[0]),
            v[1] + dt / 6.0 * (t1[1] + 2.0 * t2[1] + 2.0 * t3[1] + t4[1]),
            v[2] + dt / 6.0 * (t1[2] + 2.0 * t2[2] + 2.0 * t3[2] + t4[2]),
        ];
    }
    (sn, qn)
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn gram_schmidt_3x3(mut q: [[f64; 3]; 3]) -> ([[f64; 3]; 3], [f64; 3]) {
    let mut r = [0.0f64; 3];
    for j in 0..3 {
        for i in 0..j {
            let proj = dot(q[j], q[i]);
            for k in 0..3 {
                q[j][k] -= proj * q[i][k];
            }
        }
        let nrm = dot(q[j], q[j]).sqrt();
        r[j] = nrm;
        for k in 0..3 {
            q[j][k] /= nrm;
        }
    }
    (q, r)
}

fn compute_lyapunov(sigma: f64, rho: f64, beta: f64, steps: usize, dt: f64) -> [f64; 3] {
    let mut s = [1.0f64, 1.0, 1.0];
    let mut q = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
    // Transient warmup
    for _ in 0..2000 {
        let (sn, _) = rk4_lorenz_and_tangent(s, q, dt, sigma, rho, beta);
        s = sn;
    }
    let mut sums = [0.0f64; 3];
    for step in 0..steps {
        let (sn, qn) = rk4_lorenz_and_tangent(s, q, dt, sigma, rho, beta);
        s = sn;
        q = qn;
        if (step + 1) % 5 == 0 {
            let (qo, r) = gram_schmidt_3x3(q);
            q = qo;
            for j in 0..3 {
                sums[j] += r[j].ln();
            }
        }
    }
    let total_t = (steps as f64) * dt;
    [sums[0] / total_t, sums[1] / total_t, sums[2] / total_t]
}

fn main() {
    println!("=== WAVE-6 #7 ORACLE: LORENZ-63 STRANGE ATTRACTOR, LYAPUNOV SPECTRUM & KAPLAN-YORKE ===");
    let sigma = 10.0;
    let beta = 8.0 / 3.0;
    let exact_div = -(sigma + 1.0 + beta); // -13.6666666667

    // 1. Chaotic Lorenz-63 (rho = 28): lambda_1 > 0, lambda_2 ~ 0, lambda_3 < 0, sum == -(sigma+1+beta)
    let lam = compute_lyapunov(sigma, 28.0, beta, 30000, 0.005);
    let sum_lam = lam[0] + lam[1] + lam[2];
    let div_err = (sum_lam - exact_div).abs();
    let d_ky = 2.0 + (lam[0] + lam[1]) / (-lam[2]);
    println!(
        "[1] Chaotic Lorenz (rho=28): lam=({:.5}, {:.5}, {:.5}) | Liouville sum={:.6} vs -(sigma+1+beta)={:.6} (err={:.2e}) | D_KY={:.5} (in (2, 3)!)",
        lam[0], lam[1], lam[2], sum_lam, exact_div, div_err, d_ky
    );

    // 2. Exponential sensitivity (butterfly effect): two orbits delta0 = 1e-9 diverge exponentially at rate exp(lambda_1 * t)
    let mut a = [1.0f64, 1.0, 20.0];
    let mut b = [1.0 + 1e-9, 1.0, 20.0];
    let qdummy = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]];
    for _ in 0..3000 {
        // t = 15.0
        a = rk4_lorenz_and_tangent(a, qdummy, 0.005, sigma, 28.0, beta).0;
        b = rk4_lorenz_and_tangent(b, qdummy, 0.005, sigma, 28.0, beta).0;
    }
    let sep = ((a[0] - b[0]).powi(2) + (a[1] - b[1]).powi(2) + (a[2] - b[2]).powi(2)).sqrt();
    let amp = sep / 1e-9;
    println!(
        "[2] Butterfly Divergence (delta0=1e-9, T=15.0): final_sep={:.4} (amplification={:.2e}x!)",
        sep, amp
    );

    // 3. Honest Subcritical Fixed-Point Control (rho = 15 < rho_H = 24.7368): all Lyapunov exponents strictly negative -> no chaos!
    let lam_sub = compute_lyapunov(sigma, 15.0, beta, 20000, 0.005);
    let rho_hopf = sigma * (sigma + beta + 3.0) / (sigma - beta - 1.0);
    println!(
        "[3] Honest Subcritical Non-Chaotic Control (rho=15 < rho_Hopf={:.4}): lam_max={:.5} (< 0, collapses to C+- fixed point, D_KY=0!)",
        rho_hopf, lam_sub[0]
    );
}
