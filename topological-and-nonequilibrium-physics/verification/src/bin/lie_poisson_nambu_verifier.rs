// Round 7 Stage 1 — Exact Rust Oracle for Lie-Poisson Coadjoint-Orbit Splitting,
// Nambu Multi-Bracket Mechanics & Zeitlin su(N) Finite-Mode 2D Euler Vorticity.
// Compile: rustc -O verification/src/bin/lie_poisson_nambu_oracle.rs -o verification/src/bin/lie_poisson_nambu_oracle

use std::env;

const YOSHIDA_W1: f64 = 1.351_207_191_959_657_8; // 1 / (2 - 2^(1/3))
const YOSHIDA_W0: f64 = -1.702_414_383_919_315_3; // -2^(1/3) / (2 - 2^(1/3))

// =========================================================================
// Part 1: Free Rigid Body on so(3)* (Lie-Poisson & Nambu 3-Bracket)
// =========================================================================

#[inline]
fn rb_energy(m: [f64; 3], inv_i: [f64; 3]) -> f64 {
    0.5 * (m[0] * m[0] * inv_i[0] + m[1] * m[1] * inv_i[1] + m[2] * m[2] * inv_i[2])
}

#[inline]
fn rb_casimir(m: [f64; 3]) -> f64 {
    0.5 * (m[0] * m[0] + m[1] * m[1] + m[2] * m[2])
}

#[inline]
fn rb_rhs(m: [f64; 3], inv_i: [f64; 3]) -> [f64; 3] {
    // dm/dt = m x grad(H) = -grad(H) x grad(C)
    let w = [m[0] * inv_i[0], m[1] * inv_i[1], m[2] * inv_i[2]];
    [
        m[1] * w[2] - m[2] * w[1],
        m[2] * w[0] - m[0] * w[2],
        m[0] * w[1] - m[1] * w[0],
    ]
}

#[inline]
fn rot_axis_1(m: [f64; 3], inv_i0: f64, dt: f64) -> [f64; 3] {
    let th = m[0] * inv_i0 * dt;
    let (s, c) = th.sin_cos();
    [m[0], m[1] * c + m[2] * s, -m[1] * s + m[2] * c]
}

#[allow(dead_code)]
#[inline]
fn rot_axis_2(m: [f64; 3], inv_i1: f64, dt: f64) -> [f64; 3] {
    let th = m[1] * inv_i1 * dt;
    let (s, c) = th.sin_cos();
    [-m[2] * s + m[0] * c, m[1], m[2] * c + m[0] * s]
}

#[inline]
fn rot_axis_3(m: [f64; 3], inv_i2: f64, dt: f64) -> [f64; 3] {
    let th = m[2] * inv_i2 * dt;
    let (s, c) = th.sin_cos();
    [m[0] * c + m[1] * s, -m[0] * s + m[1] * c, m[2]]
}

#[inline]
fn step_lp_split2(m: [f64; 3], inv_i: [f64; 3], dt: f64) -> [f64; 3] {
    // Casimir-Shifted McLachlan Lie-Poisson Splitting:
    // H_eff = H - inv_i[1] * C has identical Lie-Poisson flow (m x grad C == 0),
    // eliminating the intermediate-axis rotation completely (exact on spherical tops!).
    let a1 = inv_i[0] - inv_i[1];
    let a3 = inv_i[2] - inv_i[1];
    let m = rot_axis_1(m, a1, 0.5 * dt);
    let m = rot_axis_3(m, a3, dt);
    rot_axis_1(m, a1, 0.5 * dt)
}

#[inline]
fn step_lp_split4(m: [f64; 3], inv_i: [f64; 3], dt: f64) -> [f64; 3] {
    let m = step_lp_split2(m, inv_i, YOSHIDA_W1 * dt);
    let m = step_lp_split2(m, inv_i, YOSHIDA_W0 * dt);
    step_lp_split2(m, inv_i, YOSHIDA_W1 * dt)
}

#[inline]
fn step_rk4(m: [f64; 3], inv_i: [f64; 3], dt: f64) -> [f64; 3] {
    let k1 = rb_rhs(m, inv_i);
    let m2 = [m[0] + 0.5 * dt * k1[0], m[1] + 0.5 * dt * k1[1], m[2] + 0.5 * dt * k1[2]];
    let k2 = rb_rhs(m2, inv_i);
    let m3 = [m[0] + 0.5 * dt * k2[0], m[1] + 0.5 * dt * k2[1], m[2] + 0.5 * dt * k2[2]];
    let k3 = rb_rhs(m3, inv_i);
    let m4 = [m[0] + dt * k3[0], m[1] + dt * k3[1], m[2] + dt * k3[2]];
    let k4 = rb_rhs(m4, inv_i);
    [
        m[0] + (dt / 6.0) * (k1[0] + 2.0 * k2[0] + 2.0 * k3[0] + k4[0]),
        m[1] + (dt / 6.0) * (k1[1] + 2.0 * k2[1] + 2.0 * k3[1] + k4[1]),
        m[2] + (dt / 6.0) * (k1[2] + 2.0 * k2[2] + 2.0 * k3[2] + k4[2]),
    ]
}

#[inline]
fn step_euler(m: [f64; 3], inv_i: [f64; 3], dt: f64) -> [f64; 3] {
    let k = rb_rhs(m, inv_i);
    [m[0] + dt * k[0], m[1] + dt * k[1], m[2] + dt * k[2]]
}

// =========================================================================
// Part 2: Zeitlin su(N) / so(N) Finite-Mode 2D Euler Isospectral Vorticity
// =========================================================================

// Skew-Hermitian complex N x N matrices (N = 5) representing Zeitlin su(5) vorticity
const ZN: usize = 5;

#[derive(Clone, Copy, Debug)]
struct C64(f64, f64);

impl C64 {
    #[inline]
    fn add(self, o: C64) -> C64 { C64(self.0 + o.0, self.1 + o.1) }
    #[inline]
    fn sub(self, o: C64) -> C64 { C64(self.0 - o.0, self.1 - o.1) }
    #[inline]
    fn mul(self, o: C64) -> C64 { C64(self.0 * o.0 - self.1 * o.1, self.0 * o.1 + self.1 * o.0) }
    #[inline]
    fn conj(self) -> C64 { C64(self.0, -self.1) }
    #[inline]
    fn scale(self, s: f64) -> C64 { C64(self.0 * s, self.1 * s) }
    #[inline]
    fn norm2(self) -> f64 { self.0 * self.0 + self.1 * self.1 }
    #[inline]
    fn div(self, o: C64) -> C64 {
        let d = o.norm2();
        C64((self.0 * o.0 + self.1 * o.1) / d, (self.1 * o.0 - self.0 * o.1) / d)
    }
}

type MatC = [[C64; ZN]; ZN];

fn mat_zero() -> MatC {
    [[C64(0.0, 0.0); ZN]; ZN]
}

fn mat_eye() -> MatC {
    let mut m = mat_zero();
    for i in 0..ZN { m[i][i] = C64(1.0, 0.0); }
    m
}

fn mat_mul(a: &MatC, b: &MatC) -> MatC {
    let mut c = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            let mut s = C64(0.0, 0.0);
            for k in 0..ZN {
                s = s.add(a[i][k].mul(b[k][j]));
            }
            c[i][j] = s;
        }
    }
    c
}

fn mat_dag(a: &MatC) -> MatC {
    let mut c = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            c[i][j] = a[j][i].conj();
        }
    }
    c
}

fn mat_comm(a: &MatC, b: &MatC) -> MatC {
    let ab = mat_mul(a, b);
    let ba = mat_mul(b, a);
    let mut c = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            c[i][j] = ab[i][j].sub(ba[i][j]);
        }
    }
    c
}

fn mat_add_scaled(a: &MatC, b: &MatC, s: f64) -> MatC {
    let mut c = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            c[i][j] = a[i][j].add(b[i][j].scale(s));
        }
    }
    c
}

fn zeitlin_stream(w: &MatC) -> MatC {
    // Symmetric positive inverse-Laplacian weights on su(N) entries: preserves skew-Hermiticity!
    let mut a = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            let k2 = ((i as f64) - (j as f64)).powi(2) + 0.5 * ((i + j) as f64) + 1.0;
            a[i][j] = w[i][j].scale(1.0 / k2);
        }
    }
    a
}

fn mat_inv_gauss(a: &MatC) -> MatC {
    let mut aug = [[C64(0.0, 0.0); 2 * ZN]; ZN];
    for i in 0..ZN {
        for j in 0..ZN {
            aug[i][j] = a[i][j];
        }
        aug[i][ZN + i] = C64(1.0, 0.0);
    }
    for col in 0..ZN {
        let mut piv = col;
        let mut best = aug[col][col].norm2();
        for r in (col + 1)..ZN {
            let n2 = aug[r][col].norm2();
            if n2 > best {
                best = n2;
                piv = r;
            }
        }
        if piv != col {
            aug.swap(col, piv);
        }
        let diag = aug[col][col];
        for j in 0..(2 * ZN) {
            aug[col][j] = aug[col][j].div(diag);
        }
        for r in 0..ZN {
            if r != col {
                let fac = aug[r][col];
                for j in 0..(2 * ZN) {
                    aug[r][j] = aug[r][j].sub(fac.mul(aug[col][j]));
                }
            }
        }
    }
    let mut inv = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            inv[i][j] = aug[i][ZN + j];
        }
    }
    inv
}

fn zeitlin_casimirs(w: &MatC) -> (f64, f64, f64, f64) {
    // C2 = -0.5 * Re(Tr(W^2)) (quadratic enstrophy), C3 = Im(Tr(W^3)), C4 = Re(Tr(W^4)), E = -0.5 * Re(Tr(A*W))
    let w2 = mat_mul(w, w);
    let w3 = mat_mul(&w2, w);
    let w4 = mat_mul(&w2, &w2);
    let a = zeitlin_stream(w);
    let aw = mat_mul(&a, w);
    let mut tr2 = 0.0;
    let mut tr3 = 0.0;
    let mut tr4 = 0.0;
    let mut tre = 0.0;
    for i in 0..ZN {
        tr2 += w2[i][i].0;
        tr3 += w3[i][i].1;
        tr4 += w4[i][i].0;
        tre += aw[i][i].0;
    }
    (-0.5 * tr2, tr3, tr4, -0.5 * tre)
}

fn zeitlin_step_cayley(w0: &MatC, dt: f64) -> MatC {
    // Exact Isospectral Unitary Cayley Midpoint:
    // U = (I - (dt/2)*A_mid)^(-1) * (I + (dt/2)*A_mid) in SU(N), W1 = U * W0 * U^dag
    let eye = mat_eye();
    let mut w1 = *w0;
    for _ in 0..20 {
        let mut w_mid = mat_zero();
        for i in 0..ZN {
            for j in 0..ZN {
                w_mid[i][j] = w0[i][j].add(w1[i][j]).scale(0.5);
            }
        }
        let a_mid = zeitlin_stream(&w_mid);
        let lhs = mat_add_scaled(&eye, &a_mid, -0.5 * dt);
        let rhs = mat_add_scaled(&eye, &a_mid, 0.5 * dt);
        let u = mat_mul(&mat_inv_gauss(&lhs), &rhs);
        let u_dag = mat_dag(&u);
        let w_next = mat_mul(&mat_mul(&u, w0), &u_dag);
        let mut diff = 0.0_f64;
        for i in 0..ZN {
            for j in 0..ZN {
                diff += w_next[i][j].sub(w1[i][j]).norm2();
            }
        }
        w1 = w_next;
        if diff.sqrt() < 1e-15 {
            break;
        }
    }
    w1
}

fn zeitlin_step_rk4(w0: &MatC, dt: f64) -> MatC {
    let rhs = |w: &MatC| -> MatC {
        let a = zeitlin_stream(w);
        mat_comm(&a, w)
    };
    let k1 = rhs(w0);
    let w2 = mat_add_scaled(w0, &k1, 0.5 * dt);
    let k2 = rhs(&w2);
    let w3 = mat_add_scaled(w0, &k2, 0.5 * dt);
    let k3 = rhs(&w3);
    let w4 = mat_add_scaled(w0, &k3, dt);
    let k4 = rhs(&w4);
    let mut out = mat_zero();
    for i in 0..ZN {
        for j in 0..ZN {
            let sum = k1[i][j]
                .add(k2[i][j].scale(2.0))
                .add(k3[i][j].scale(2.0))
                .add(k4[i][j]);
            out[i][j] = w0[i][j].add(sum.scale(dt / 6.0));
        }
    }
    out
}

fn init_zeitlin_vorticity() -> MatC {
    let mut w = mat_zero();
    for i in 0..ZN {
        for j in (i + 1)..ZN {
            let re = 0.4 * ((i + 2 * j) as f64).sin();
            let im = 0.35 * ((2 * i + j + 1) as f64).cos();
            w[i][j] = C64(re, im);
            w[j][i] = C64(-re, im); // W^dag = -W
        }
    }
    // Traceless purely imaginary diagonal
    let diag_im = [0.25, -0.40, 0.30, -0.35, 0.20];
    for i in 0..ZN {
        w[i][i] = C64(0.0, diag_im[i]);
    }
    w
}

fn run_benchmark() {
    // 1. 50,000-step Asymmetric Rigid Body + Dzhanibekov Tennis-Racket Flip
    let inv_i = [1.0 / 1.0, 1.0 / 2.0, 1.0 / 3.0];
    let m0 = [0.05, 1.0, 0.02]; // near unstable intermediate axis e2 -> Dzhanibekov flip!
    let h0 = rb_energy(m0, inv_i);
    let c0 = rb_casimir(m0);
    let dt = 0.10;
    let steps = 50_000usize;

    let mut m_lp4 = m0;
    let mut m_lp2 = m0;
    let mut m_rk4 = m0;
    let mut lp4_dh = 0.0_f64;
    let mut lp4_dc = 0.0_f64;
    let mut lp2_dh = 0.0_f64;
    let mut lp2_dc = 0.0_f64;
    let mut rk4_dh = 0.0_f64;
    let mut rk4_dc = 0.0_f64;
    let mut flips_lp4 = 0usize;
    let mut prev_sign = m_lp4[1] >= 0.0;

    for _ in 0..steps {
        m_lp4 = step_lp_split4(m_lp4, inv_i, dt);
        let cur_sign = m_lp4[1] >= 0.0;
        if cur_sign != prev_sign {
            flips_lp4 += 1;
            prev_sign = cur_sign;
        }
        lp4_dh = lp4_dh.max((rb_energy(m_lp4, inv_i) - h0).abs());
        lp4_dc = lp4_dc.max((rb_casimir(m_lp4) - c0).abs());

        m_lp2 = step_lp_split2(m_lp2, inv_i, dt);
        lp2_dh = lp2_dh.max((rb_energy(m_lp2, inv_i) - h0).abs());
        lp2_dc = lp2_dc.max((rb_casimir(m_lp2) - c0).abs());

        m_rk4 = step_rk4(m_rk4, inv_i, dt);
        rk4_dh = rk4_dh.max((rb_energy(m_rk4, inv_i) - h0).abs());
        rk4_dc = rk4_dc.max((rb_casimir(m_rk4) - c0).abs());
    }

    // Explicit Euler negative control (1,000 steps)
    let mut m_eu = m0;
    let mut eu_dc = 0.0_f64;
    let mut eu_dh = 0.0_f64;
    for _ in 0..1000 {
        m_eu = step_euler(m_eu, inv_i, dt);
        eu_dc = eu_dc.max((rb_casimir(m_eu) - c0).abs());
        eu_dh = eu_dh.max((rb_energy(m_eu, inv_i) - h0).abs());
    }

    // Spherical top zero-torque control (I1 = I2 = I3 = 2.0)
    let inv_sph = [0.5, 0.5, 0.5];
    let m_sph0 = [0.7, -0.5, 0.9];
    let mut m_sph = m_sph0;
    let mut sph_dm = 0.0_f64;
    for _ in 0..10_000 {
        m_sph = step_lp_split4(m_sph, inv_sph, dt);
        let d = ((m_sph[0] - m_sph0[0]).powi(2)
            + (m_sph[1] - m_sph0[1]).powi(2)
            + (m_sph[2] - m_sph0[2]).powi(2))
        .sqrt();
        sph_dm = sph_dm.max(d);
    }

    // 2. Zeitlin su(5) Finite-Mode 2D Euler Vorticity (2,000 steps, dt = 0.12)
    let w0 = init_zeitlin_vorticity();
    let (c2_0, c3_0, c4_0, e_0) = zeitlin_casimirs(&w0);
    let mut wc = w0;
    let mut wr = w0;
    let zdt = 0.12;
    let zsteps = 2000usize;
    let (mut zc_dc2, mut zc_dc3, mut zc_dc4, mut zc_de) = (0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64);
    let (mut zr_dc2, mut zr_dc3, mut zr_dc4, mut zr_de) = (0.0_f64, 0.0_f64, 0.0_f64, 0.0_f64);
    for _ in 0..zsteps {
        wc = zeitlin_step_cayley(&wc, zdt);
        let (c2, c3, c4, e) = zeitlin_casimirs(&wc);
        zc_dc2 = zc_dc2.max((c2 - c2_0).abs());
        zc_dc3 = zc_dc3.max((c3 - c3_0).abs());
        zc_dc4 = zc_dc4.max((c4 - c4_0).abs());
        zc_de = zc_de.max((e - e_0).abs());

        wr = zeitlin_step_rk4(&wr, zdt);
        let (r2, r3, r4, re) = zeitlin_casimirs(&wr);
        zr_dc2 = zr_dc2.max((r2 - c2_0).abs());
        zr_dc3 = zr_dc3.max((r3 - c3_0).abs());
        zr_dc4 = zr_dc4.max((r4 - c4_0).abs());
        zr_de = zr_de.max((re - e_0).abs());
    }

    println!("=== ROUND 7 LIE-POISSON / NAMBU / ZEITLIN ORACLE BENCHMARK ===");
    println!("RB_50K_LP4 max_dC={:.3e} max_dH={:.3e} dzhanibekov_flips={}", lp4_dc, lp4_dh, flips_lp4);
    println!("RB_50K_LP2 max_dC={:.3e} max_dH={:.3e}", lp2_dc, lp2_dh);
    println!(
        "RB_50K_RK4 max_dC={:.3e} max_dH={:.3e} gain_C={:.2e} gain_H={:.2e}",
        rk4_dc, rk4_dh, rk4_dc / lp4_dc.max(1e-16), rk4_dh / lp4_dh.max(1e-16)
    );
    println!("RB_1K_EULER max_dC={:.3e} max_dH={:.3e}", eu_dc, eu_dh);
    println!("RB_SPHERICAL_CTRL max_dm={:.3e}", sph_dm);
    println!(
        "ZEITLIN_2K_CAYLEY dC2={:.3e} dC3={:.3e} dC4={:.3e} dE={:.3e}",
        zc_dc2, zc_dc3, zc_dc4, zc_de
    );
    println!(
        "ZEITLIN_2K_RK4 dC2={:.3e} dC3={:.3e} dC4={:.3e} dE={:.3e} gain_C2={:.2e} gain_C3={:.2e}",
        zr_dc2, zr_dc3, zr_dc4, zr_de,
        zr_dc2 / zc_dc2.max(1e-16), zr_dc3 / zc_dc3.max(1e-16)
    );
}

fn epistemic_4d(i1: f64, i2: f64, i3: f64, dt: f64) -> f64 {
    let inv_i = [1.0 / i1.max(0.3), 1.0 / i2.max(0.3), 1.0 / i3.max(0.3)];
    let m0 = [0.25, 0.90, 0.35];
    let h0 = rb_energy(m0, inv_i);
    let c0 = rb_casimir(m0);
    let mut mlp = m0;
    let mut mrk = m0;
    let mut lp_err = 0.0_f64;
    let mut rk_err = 0.0_f64;
    let d = dt.max(0.02).min(0.25);
    for _ in 0..400 {
        mlp = step_lp_split4(mlp, inv_i, d);
        mrk = step_rk4(mrk, inv_i, d);
        lp_err = lp_err.max((rb_energy(mlp, inv_i) - h0).abs() + (rb_casimir(mlp) - c0).abs());
        rk_err = rk_err.max((rb_energy(mrk, inv_i) - h0).abs() + (rb_casimir(mrk) - c0).abs());
    }
    (1.0 + rk_err / lp_err.max(1e-15)).ln()
}

fn epistemic_2d_dzhanibekov(i2: f64, pert: f64) -> f64 {
    // Sharp Dzhanibekov intermediate-axis instability indicator:
    // Fix I1 = 1.0, I3 = 3.0. Start at m0 = (pert, sqrt(1 - pert^2), 0.01).
    // When 1.0 < I2 < 3.0 (intermediate axis!), e2 is a hyperbolic saddle -> huge flip excursion ~ 2.0!
    // When I2 < 1.0 or I2 > 3.0 (minor/major axis!), e2 is an Arnold-stable center -> excursion ~ |pert|!
    let i1 = 1.0;
    let i3 = 3.0;
    let inv_i = [1.0 / i1, 1.0 / i2.max(0.4), 1.0 / i3];
    let p = pert.max(-0.5).min(0.5);
    let m0 = [p, (1.0 - p * p - 0.0001).max(0.01).sqrt(), 0.01];
    let mut m = m0;
    let mut min_m2 = m[1];
    for _ in 0..600 {
        m = step_lp_split4(m, inv_i, 0.05);
        if m[1] < min_m2 {
            min_m2 = m[1];
        }
    }
    // Flip depth: 1.0 - min_m2 (jumps sharply across I2 = 1.0 and I2 = 3.0!)
    m0[1] - min_m2
}

fn emit_trajectory() {
    // Emit [t, m1, dm1/dt] along an asymmetric rigid body Nambu trajectory for LagrangianExtractorV18
    let inv_i = [1.0, 0.5, 1.0 / 3.0];
    let mut m = [0.85, 0.40, 0.30];
    let dt = 0.08;
    for k in 0..60 {
        let t = (k as f64) * dt;
        let dm = rb_rhs(m, inv_i);
        println!("{:.8},{:.8},{:.8}", t, m[0], dm[0]);
        m = step_lp_split4(m, inv_i, dt);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        run_benchmark();
        return;
    }
    match args[1].as_str() {
        "--benchmark" => run_benchmark(),
        "--epistemic4d" => {
            if args.len() >= 6 {
                let i1: f64 = args[2].parse().unwrap_or(1.0);
                let i2: f64 = args[3].parse().unwrap_or(2.0);
                let i3: f64 = args[4].parse().unwrap_or(3.0);
                let dt: f64 = args[5].parse().unwrap_or(0.08);
                println!("{:.12e}", epistemic_4d(i1, i2, i3, dt));
            }
        }
        "--epistemic2d" => {
            if args.len() >= 4 {
                let i2: f64 = args[2].parse().unwrap_or(2.0);
                let pert: f64 = args[3].parse().unwrap_or(0.05);
                println!("{:.12e}", epistemic_2d_dzhanibekov(i2, pert));
            }
        }
        "--trajectory" => emit_trajectory(),
        _ => run_benchmark(),
    }
}
