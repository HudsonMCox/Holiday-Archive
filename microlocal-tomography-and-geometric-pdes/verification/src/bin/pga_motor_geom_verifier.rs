// Stage 1 Exact Rust Oracle for Round 8:
// Projective Geometric Algebra (PGA, Cl_{3,0,1}), Study-Quadric Motor Lie Algebras,
// Exact Chasles Screw Exponential/Logarithm (ScLERP), & Division-Free Plucker Incidence.
// Strictly ZERO twistor theory.

use std::env;
use std::f64::consts::PI;
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
struct Quat {
    w: f64,
    x: f64,
    y: f64,
    z: f64,
}

impl Quat {
    #[inline]
    fn new(w: f64, x: f64, y: f64, z: f64) -> Self {
        Self { w, x, y, z }
    }
    #[inline]
    fn mul(self, o: Self) -> Self {
        Self {
            w: self.w * o.w - self.x * o.x - self.y * o.y - self.z * o.z,
            x: self.w * o.x + self.x * o.w + self.y * o.z - self.z * o.y,
            y: self.w * o.y - self.x * o.z + self.y * o.w + self.z * o.x,
            z: self.w * o.z + self.x * o.y - self.y * o.x + self.z * o.w,
        }
    }
    #[inline]
    fn add(self, o: Self) -> Self {
        Self::new(self.w + o.w, self.x + o.x, self.y + o.y, self.z + o.z)
    }
    #[inline]
    fn scale(self, s: f64) -> Self {
        Self::new(self.w * s, self.x * s, self.y * s, self.z * s)
    }
    #[inline]
    fn conj(self) -> Self {
        Self::new(self.w, -self.x, -self.y, -self.z)
    }
    #[inline]
    fn dot(self, o: Self) -> f64 {
        self.w * o.w + self.x * o.x + self.y * o.y + self.z * o.z
    }
    #[inline]
    fn norm_sq(self) -> f64 {
        self.dot(self)
    }
}

/// Even-subalgebra PGA Motor M = r + I * d in Cl^+_{3,0,1} (I^2 = 0).
#[derive(Clone, Copy, Debug)]
struct PgaMotor {
    r: Quat,
    d: Quat,
}

impl PgaMotor {
    #[inline]
    fn identity() -> Self {
        Self {
            r: Quat::new(1.0, 0.0, 0.0, 0.0),
            d: Quat::new(0.0, 0.0, 0.0, 0.0),
        }
    }
    #[inline]
    fn mul(self, o: Self) -> Self {
        Self {
            r: self.r.mul(o.r),
            d: self.r.mul(o.d).add(self.d.mul(o.r)),
        }
    }
    #[inline]
    fn reverse(self) -> Self {
        Self {
            r: self.r.conj(),
            d: self.d.conj(),
        }
    }
    #[inline]
    fn study_quadric_residual(self) -> f64 {
        self.r.dot(self.d)
    }
    /// Exact Study-quadric renormalization projecting back onto M * ~M = 1 in O(1) ops!
    #[inline]
    fn normalize(self) -> Self {
        let nr2 = self.r.norm_sq();
        let inv_n = 1.0 / nr2.sqrt();
        let r = self.r.scale(inv_n);
        let d_scaled = self.d.scale(inv_n);
        let study = r.dot(d_scaled);
        let d = d_scaled.add(r.scale(-study));
        Self { r, d }
    }
    /// Exact PGA motor sandwich action on 3D point p = (x, y, z).
    #[inline]
    fn transform_point(self, p: [f64; 3]) -> [f64; 3] {
        let pq = Quat::new(0.0, p[0], p[1], p[2]);
        let r_conj = self.r.conj();
        let rot_p = self.r.mul(pq).mul(r_conj);
        let t_q = self.d.mul(r_conj).scale(2.0);
        [rot_p.x + t_q.x, rot_p.y + t_q.y, rot_p.z + t_q.z]
    }
    /// Exact screw exponential exp(B) for bivector B = (axis_theta, dual_vec) with zero singularity at theta -> 0!
    fn exp_screw(rot_vec: [f64; 3], dual_vec: [f64; 3]) -> Self {
        // Generator B = 0.5 * (rot_vec * I_vec + I * dual_vec * I_vec)
        let wx = 0.5 * rot_vec[0];
        let wy = 0.5 * rot_vec[1];
        let wz = 0.5 * rot_vec[2];
        let vx = 0.5 * dual_vec[0];
        let vy = 0.5 * dual_vec[1];
        let vz = 0.5 * dual_vec[2];
        let half_th2 = wx * wx + wy * wy + wz * wz;
        let dot_wv = wx * vx + wy * vy + wz * vz;
        if half_th2 < 1e-12 {
            // Smooth Taylor expansion — exact to O(theta^6), zero 0/0 singularity!
            let c = 1.0 - half_th2 / 2.0 + half_th2 * half_th2 / 24.0;
            let sinc = 1.0 - half_th2 / 6.0 + half_th2 * half_th2 / 120.0;
            let dsinc = -1.0 / 3.0 + half_th2 / 30.0; // (cos(a) - sinc(a)) / a^2
            let r = Quat::new(c, sinc * wx, sinc * wy, sinc * wz);
            let d0 = -sinc * dot_wv;
            let coeff = dsinc * dot_wv;
            let d = Quat::new(
                d0,
                sinc * vx + coeff * wx,
                sinc * vy + coeff * wy,
                sinc * vz + coeff * wz,
            );
            Self { r, d }
        } else {
            let a = half_th2.sqrt();
            let (sa, ca) = a.sin_cos();
            let sinc = sa / a;
            let pitch_half = dot_wv / a;
            let r = Quat::new(ca, sinc * wx, sinc * wy, sinc * wz);
            let d0 = -sa * pitch_half;
            let scale_v = sinc;
            let scale_w = (ca - sinc) * dot_wv / half_th2;
            let d = Quat::new(
                d0,
                scale_v * vx + scale_w * wx,
                scale_v * vy + scale_w * wy,
                scale_v * vz + scale_w * wz,
            );
            Self { r, d }
        }
    }
    /// Exact screw logarithm log(M) -> (rot_vec, dual_vec) with smooth pure-translation limit!
    fn log_screw(self) -> ([f64; 3], [f64; 3]) {
        // Ensure shortest arc (r.w >= 0)
        let m = if self.r.w < 0.0 {
            Self {
                r: self.r.scale(-1.0),
                d: self.d.scale(-1.0),
            }
        } else {
            self
        };
        let v_norm2 = m.r.x * m.r.x + m.r.y * m.r.y + m.r.z * m.r.z;
        if v_norm2 < 1e-14 {
            // Pure translation branch: M = 1 + 0.5 * I * t
            return (
                [2.0 * m.r.x, 2.0 * m.r.y, 2.0 * m.r.z],
                [2.0 * m.d.x, 2.0 * m.d.y, 2.0 * m.d.z],
            );
        }
        let v_norm = v_norm2.sqrt();
        let a = v_norm.atan2(m.r.w);
        let inv_sinc = a / v_norm;
        let rot_vec = [2.0 * inv_sinc * m.r.x, 2.0 * inv_sinc * m.r.y, 2.0 * inv_sinc * m.r.z];
        let half_d = -m.d.w / v_norm;
        let coeff_r = (half_d / v_norm) * (inv_sinc * m.r.w - 1.0);
        let dual_vec = [
            2.0 * (inv_sinc * m.d.x - coeff_r * m.r.x),
            2.0 * (inv_sinc * m.d.y - coeff_r * m.r.y),
            2.0 * (inv_sinc * m.d.z - coeff_r * m.r.z),
        ];
        (rot_vec, dual_vec)
    }
    /// Exact Chasles Geodesic ScLERP(M0, M1, u) = M0 * exp(u * log(~M0 * M1)).
    fn sclerp(m0: Self, m1: Self, u: f64) -> Self {
        let rel = m0.reverse().mul(m1);
        let (rv, dv) = rel.log_screw();
        let step = Self::exp_screw(
            [u * rv[0], u * rv[1], u * rv[2]],
            [u * dv[0], u * dv[1], u * dv[2]],
        );
        m0.mul(step).normalize()
    }
    /// Naive decoupled SLERP(rotation) + LERP(translation) baseline!
    fn decoupled_slerp_lerp(m0: Self, m1: Self, u: f64) -> Self {
        let mut r1 = m1.r;
        let mut dot = m0.r.dot(r1);
        if dot < 0.0 {
            r1 = r1.scale(-1.0);
            dot = -dot;
        }
        let r_interp = if dot > 0.999999 {
            let r = m0.r.scale(1.0 - u).add(r1.scale(u));
            r.scale(1.0 / r.norm_sq().sqrt())
        } else {
            let th = dot.min(1.0).acos();
            let s0 = ((1.0 - u) * th).sin() / th.sin();
            let s1 = (u * th).sin() / th.sin();
            m0.r.scale(s0).add(r1.scale(s1))
        };
        let t0 = m0.d.mul(m0.r.conj()).scale(2.0);
        let t1 = m1.d.mul(m1.r.conj()).scale(2.0);
        let tu = t0.scale(1.0 - u).add(t1.scale(u));
        let d_interp = tu.mul(r_interp).scale(0.5);
        Self {
            r: r_interp,
            d: d_interp,
        }
    }
    /// Convert to 4x4 homogeneous SE(3) matrix (row-major).
    fn to_mat4(self) -> [f64; 16] {
        let Quat { w, x, y, z } = self.r;
        let t = self.d.mul(self.r.conj()).scale(2.0);
        [
            1.0 - 2.0 * (y * y + z * z), 2.0 * (x * y - w * z), 2.0 * (x * z + w * y), t.x,
            2.0 * (x * y + w * z), 1.0 - 2.0 * (x * x + z * z), 2.0 * (y * z - w * x), t.y,
            2.0 * (x * z - w * y), 2.0 * (y * z + w * x), 1.0 - 2.0 * (x * x + y * y), t.z,
            0.0, 0.0, 0.0, 1.0,
        ]
    }
}

fn mat4_mul(a: &[f64; 16], b: &[f64; 16]) -> [f64; 16] {
    let mut c = [0.0; 16];
    for i in 0..4 {
        for j in 0..4 {
            let mut s = 0.0;
            for k in 0..4 {
                s += a[i * 4 + k] * b[k * 4 + j];
            }
            c[i * 4 + j] = s;
        }
    }
    c
}

fn mat4_orthog_drift(m: &[f64; 16]) -> f64 {
    // ||R^T R - I||_F
    let mut err2 = 0.0;
    for i in 0..3 {
        for j in 0..3 {
            let mut dot = 0.0;
            for k in 0..3 {
                dot += m[k * 4 + i] * m[k * 4 + j];
            }
            let tgt = if i == j { 1.0 } else { 0.0 };
            err2 += (dot - tgt) * (dot - tgt);
        }
    }
    err2.sqrt()
}

fn cross(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn dot3(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

fn sub3(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}

#[derive(Clone, Copy)]
struct PluckerLine {
    d: [f64; 3], // direction Q - P
    m: [f64; 3], // moment P x Q (satisfies d . m = 0)
}

impl PluckerLine {
    fn join_points(p: [f64; 3], q: [f64; 3]) -> Self {
        Self {
            d: sub3(q, p),
            m: cross(p, q),
        }
    }
    #[inline]
    fn side(self, o: Self) -> f64 {
        dot3(self.d, o.m) + dot3(o.d, self.m)
    }
    #[inline]
    fn plucker_residual(self) -> f64 {
        dot3(self.d, self.m).abs()
    }
    /// Division-free homogeneous Plane-Line Meet: returns (hx, hy, hz, hw).
    #[inline]
    fn meet_plane_homog(self, n: [f64; 3], delta: f64) -> [f64; 4] {
        let nm = cross(n, self.m);
        [
            nm[0] - delta * self.d[0],
            nm[1] - delta * self.d[1],
            nm[2] - delta * self.d[2],
            dot3(n, self.d),
        ]
    }
}

/// Evaluate ScLERP vs decoupled SLERP+LERP screw-axis deviation & Study residual for CLI query.
fn eval_screw_query(pitch: f64, angle: f64, trans_off: f64, step_h: f64) -> (f64, f64, f64, f64) {
    // Screw axis along (0, 0, 1) offset at (trans_off, 0, 0) with rotation `angle` and pitch `pitch`
    let axis = [0.0, 0.0, 1.0];
    let c = [trans_off, 0.0, 0.0];
    let moment = cross(c, axis); // (0, -trans_off, 0)
    let rot_v = [axis[0] * angle, axis[1] * angle, axis[2] * angle];
    let dual_v = [
        (pitch * axis[0] + moment[0]) * angle,
        (pitch * axis[1] + moment[1]) * angle,
        (pitch * axis[2] + moment[2]) * angle,
    ];
    let m1 = PgaMotor::exp_screw(rot_v, dual_v);
    let m0 = PgaMotor::identity();
    // Exact midpoint along true screw motion vs ScLERP vs decoupled SLERP+LERP
    let m_exact_mid = PgaMotor::exp_screw(
        [0.5 * rot_v[0], 0.5 * rot_v[1], 0.5 * rot_v[2]],
        [0.5 * dual_v[0], 0.5 * dual_v[1], 0.5 * dual_v[2]],
    );
    let m_sclerp = PgaMotor::sclerp(m0, m1, 0.5);
    let m_dec = PgaMotor::decoupled_slerp_lerp(m0, m1, 0.5);
    let probe = [trans_off + 1.0, 0.5, 0.0];
    let p_ex = m_exact_mid.transform_point(probe);
    let p_sc = m_sclerp.transform_point(probe);
    let p_dc = m_dec.transform_point(probe);
    let err_sc = sub3(p_ex, p_sc);
    let err_dc = sub3(p_ex, p_dc);
    let sclerp_err = dot3(err_sc, err_sc).sqrt();
    let dec_err = dot3(err_dc, err_dc).sqrt();

    // Small-step integration drift over 200 steps of step_h
    let h = step_h.max(1e-4);
    let step_m = PgaMotor::exp_screw(
        [h * rot_v[0], h * rot_v[1], h * rot_v[2]],
        [h * dual_v[0], h * dual_v[1], h * dual_v[2]],
    );
    let mut cur = PgaMotor::identity();
    for _ in 0..200 {
        cur = cur.mul(step_m);
    }
    (sclerp_err, dec_err, cur.study_quadric_residual().abs(), m1.study_quadric_residual().abs())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "query_pga" {
        let pitch: f64 = args[2].parse().unwrap_or(0.5);
        let angle: f64 = args[3].parse().unwrap_or(1.5);
        let trans_off: f64 = args[4].parse().unwrap_or(2.0);
        let step_h: f64 = args[5].parse().unwrap_or(0.02);
        let (sc_err, dc_err, study_drift, m1_study) = eval_screw_query(pitch, angle, trans_off, step_h);
        println!("{:.10e} {:.10e} {:.10e} {:.10e}", sc_err, dc_err, study_drift, m1_study);
        return;
    }
    if args.len() >= 2 && args[1] == "query_traj" {
        // Export rigid screw-oscillator coordinate q(t) = x(t) along a Chasles screw orbit
        let step = PgaMotor::exp_screw([0.0, 0.0, 0.12], [0.0, -0.24, 0.04]);
        let mut m = PgaMotor::identity();
        let p0 = [2.5, 0.0, 0.0];
        for t in 0..24 {
            let pt = m.transform_point(p0);
            println!("{} {:.8} {:.8} {:.8}", t, pt[0], pt[1], pt[2]);
            m = m.mul(step).normalize();
        }
        return;
    }

    println!("=== ROUND 8 ORACLE: PGA Cl_{{3,0,1}}, STUDY-QUADRIC MOTORS & PLUCKER INCIDENCE ===");

    // 1. 10,000-step rigid-body integration: PGA Motor vs Naive 4x4 Matrix
    let steps = 10_000usize;
    let inc = PgaMotor::exp_screw([0.0031, -0.0027, 0.0043], [0.0019, 0.0023, -0.0011]);
    let inc_mat = inc.to_mat4();
    let t0 = Instant::now();
    let mut m_acc = PgaMotor::identity();
    for _ in 0..steps {
        m_acc = m_acc.mul(inc).normalize();
    }
    let us_pga = t0.elapsed().as_secs_f64() * 1e6;

    let t1 = Instant::now();
    let mut mat_acc = PgaMotor::identity().to_mat4();
    for _ in 0..steps {
        mat_acc = mat4_mul(&mat_acc, &inc_mat);
    }
    let us_mat = t1.elapsed().as_secs_f64() * 1e6;

    let mat_pga = m_acc.to_mat4();
    println!("\n[1] 10,000-Step SE(3) Rigid-Body Integration (PGA Motor vs 4x4 Homogeneous Matrix):");
    println!(
        "  PGA Motor (Study-normalized): orthog_drift={:.2e} | study_res={:.2e} | time={:.1}us",
        mat4_orthog_drift(&mat_pga), m_acc.study_quadric_residual().abs(), us_pga
    );
    println!(
        "  Naive 4x4 Matrix            : orthog_drift={:.2e} | time={:.1}us ({:.2}x PGA speedup)",
        mat4_orthog_drift(&mat_acc), us_mat, us_mat / us_pga.max(1e-6)
    );

    // 2. ScLERP vs Decoupled SLERP+LERP + Pure-Translation Singularity (angle -> 0)
    println!("\n[2] Exact ScLERP vs Decoupled SLERP+LERP across Screw Angle (incl. angle -> 0 singularity!):");
    for &(ang, off, pitch) in &[(1e-9, 2.0, 1.0), (1e-5, 2.0, 1.0), (0.8, 2.0, 0.5), (2.2, 2.0, 0.5), (PI - 0.1, 2.0, 0.5)] {
        let (sc_err, dc_err, _, st) = eval_screw_query(pitch, ang, off, 0.01);
        println!(
            "  angle={:.1e} off={:.1} pitch={:.1} | ScLERP_err={:.2e} | Decoupled_err={:.4} | StudyRes={:.2e}",
            ang, off, pitch, sc_err, dc_err, st
        );
    }

    // 3. Division-Free Plucker Ray-Triangle & Ray-Plane Meet Verification
    let a = [0.0, 0.0, 2.0];
    let b = [2.0, 0.0, 2.0];
    let c = [0.0, 2.0, 2.0];
    let e_ab = PluckerLine::join_points(a, b);
    let e_bc = PluckerLine::join_points(b, c);
    let e_ca = PluckerLine::join_points(c, a);
    let ray_hit = PluckerLine::join_points([0.4, 0.4, 0.0], [0.4, 0.4, 1.0]);
    let ray_par = PluckerLine::join_points([0.4, 0.4, 0.0], [1.4, 0.4, 0.0]);
    let s1 = ray_hit.side(e_ab);
    let s2 = ray_hit.side(e_bc);
    let s3 = ray_hit.side(e_ca);
    let hit = (s1 >= 0.0 && s2 >= 0.0 && s3 >= 0.0) || (s1 <= 0.0 && s2 <= 0.0 && s3 <= 0.0);
    let meet_hit = ray_hit.meet_plane_homog([0.0, 0.0, 1.0], -2.0);
    let meet_par = ray_par.meet_plane_homog([0.0, 0.0, 1.0], -2.0);
    println!("\n[3] Division-Free Plucker Ray-Triangle & Homogeneous Plane Meet:");
    println!(
        "  Plucker d.m residual={:.2e} | RayHit={} (sides={:.2},{:.2},{:.2}) | MeetPt=({:.3},{:.3},{:.3}) | ParallelMeet_w={:.2e} (ideal point, 0 NaN!)",
        ray_hit.plucker_residual(), hit, s1, s2, s3,
        meet_hit[0] / meet_hit[3], meet_hit[1] / meet_hit[3], meet_hit[2] / meet_hit[3], meet_par[3]
    );
}
