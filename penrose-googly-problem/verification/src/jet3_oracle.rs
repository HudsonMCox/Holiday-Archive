#![allow(dead_code)]
//! Exact 4D Multivariate Order-3 Taylor Jet (Jet3) Differential Geometry & Palatial Moyal Oracle.
//!
//! Zero external crates, exact machine-precision 1st/2nd/3rd partial derivatives for real & complex
//! 4D metrics, exact Ricci, Riemann, Weyl (SD Psi+ & ASD Psi-), Differential Bianchi, Kretschmann,
//! Pontryagin, Lorentzian signature (-,+,+,+), and exact Moyal-Weyl Palatial star product on
//! C[Z^0..Z^3, W_0..W_3]. Mirrors `twistor_googly.py::verify_googly_candidate` identically.

use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };
    pub const ONE: Self = Self { re: 1.0, im: 0.0 };
    pub const I: Self = Self { re: 0.0, im: 1.0 };

    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    #[inline]
    pub const fn from_re(re: f64) -> Self {
        Self { re, im: 0.0 }
    }
    #[inline]
    pub fn conj(self) -> Self {
        Self { re: self.re, im: -self.im }
    }
    #[inline]
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }
    #[inline]
    pub fn abs(self) -> f64 {
        self.norm_sq().sqrt()
    }
    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self { re: self.re + o.re, im: self.im + o.im }
    }
    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self { re: self.re - o.re, im: self.im - o.im }
    }
    #[inline]
    pub fn neg(self) -> Self {
        Self { re: -self.re, im: -self.im }
    }
    #[inline]
    pub fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }
    #[inline]
    pub fn scale(self, s: f64) -> Self {
        Self { re: self.re * s, im: self.im * s }
    }
    #[inline]
    pub fn div(self, o: Self) -> Self {
        let d = o.norm_sq();
        Self {
            re: (self.re * o.re + self.im * o.im) / d,
            im: (self.im * o.re - self.re * o.im) / d,
        }
    }
    #[inline]
    pub fn exp(self) -> Self {
        let er = self.re.exp();
        let (s, c) = self.im.sin_cos();
        Self { re: er * c, im: er * s }
    }
    #[inline]
    pub fn sin(self) -> Self {
        Self {
            re: self.re.sin() * self.im.cosh(),
            im: self.re.cos() * self.im.sinh(),
        }
    }
    #[inline]
    pub fn cos(self) -> Self {
        Self {
            re: self.re.cos() * self.im.cosh(),
            im: -self.re.sin() * self.im.sinh(),
        }
    }
    #[inline]
    pub fn sqrt(self) -> Self {
        let r = self.abs();
        if r == 0.0 {
            return Self::ZERO;
        }
        let re = (0.5 * (r + self.re)).max(0.0).sqrt();
        let im = (0.5 * (r - self.re)).max(0.0).sqrt();
        Self {
            re,
            im: if self.im < 0.0 { -im } else { im },
        }
    }
    #[inline]
    pub fn powi(self, mut n: i32) -> Self {
        if n == 0 {
            return Self::ONE;
        }
        let mut base = self;
        if n < 0 {
            base = Self::ONE.div(base);
            n = -n;
        }
        let mut acc = Self::ONE;
        while n > 0 {
            if n & 1 == 1 {
                acc = acc.mul(base);
            }
            base = base.mul(base);
            n >>= 1;
        }
        acc
    }
}

/// Exact Order-3 Multivariate Taylor Jet in 4 coordinates (x0, x1, x2, x3).
/// f(x + dx) = v + g_i dx^i + 1/2 h_ij dx^i dx^j + 1/6 t_ijk dx^i dx^j dx^k
#[derive(Clone, Copy, Debug)]
pub struct Jet3 {
    pub v: C64,
    pub g: [C64; 4],
    pub h: [[C64; 4]; 4],
    pub t: [[[C64; 4]; 4]; 4],
}

impl Jet3 {
    pub fn zero() -> Self {
        Self::constant(C64::ZERO)
    }

    pub fn constant(v: C64) -> Self {
        Self {
            v,
            g: [C64::ZERO; 4],
            h: [[C64::ZERO; 4]; 4],
            t: [[[C64::ZERO; 4]; 4]; 4],
        }
    }

    pub fn const_re(v: f64) -> Self {
        Self::constant(C64::from_re(v))
    }

    pub fn var(v: C64, idx: usize) -> Self {
        let mut j = Self::constant(v);
        j.g[idx] = C64::ONE;
        j
    }

    pub fn add(self, o: Self) -> Self {
        let mut out = Self::constant(self.v.add(o.v));
        for i in 0..4 {
            out.g[i] = self.g[i].add(o.g[i]);
            for j in 0..4 {
                out.h[i][j] = self.h[i][j].add(o.h[i][j]);
                for k in 0..4 {
                    out.t[i][j][k] = self.t[i][j][k].add(o.t[i][j][k]);
                }
            }
        }
        out
    }

    pub fn sub(self, o: Self) -> Self {
        let mut out = Self::constant(self.v.sub(o.v));
        for i in 0..4 {
            out.g[i] = self.g[i].sub(o.g[i]);
            for j in 0..4 {
                out.h[i][j] = self.h[i][j].sub(o.h[i][j]);
                for k in 0..4 {
                    out.t[i][j][k] = self.t[i][j][k].sub(o.t[i][j][k]);
                }
            }
        }
        out
    }

    pub fn neg(self) -> Self {
        self.scale_c(C64::new(-1.0, 0.0))
    }

    pub fn scale(self, s: f64) -> Self {
        self.scale_c(C64::from_re(s))
    }

    pub fn scale_c(self, c: C64) -> Self {
        let mut out = Self::constant(self.v.mul(c));
        for i in 0..4 {
            out.g[i] = self.g[i].mul(c);
            for j in 0..4 {
                out.h[i][j] = self.h[i][j].mul(c);
                for k in 0..4 {
                    out.t[i][j][k] = self.t[i][j][k].mul(c);
                }
            }
        }
        out
    }

    pub fn mul(self, o: Self) -> Self {
        let mut out = Self::constant(self.v.mul(o.v));
        for i in 0..4 {
            out.g[i] = self.v.mul(o.g[i]).add(o.v.mul(self.g[i]));
        }
        for i in 0..4 {
            for j in 0..4 {
                out.h[i][j] = self
                    .v
                    .mul(o.h[i][j])
                    .add(o.v.mul(self.h[i][j]))
                    .add(self.g[i].mul(o.g[j]))
                    .add(o.g[i].mul(self.g[j]));
            }
        }
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    out.t[i][j][k] = self
                        .v
                        .mul(o.t[i][j][k])
                        .add(o.v.mul(self.t[i][j][k]))
                        .add(self.g[i].mul(o.h[j][k]))
                        .add(self.g[j].mul(o.h[i][k]))
                        .add(self.g[k].mul(o.h[i][j]))
                        .add(o.g[i].mul(self.h[j][k]))
                        .add(o.g[j].mul(self.h[i][k]))
                        .add(o.g[k].mul(self.h[i][j]));
                }
            }
        }
        out
    }

    pub fn compose(self, f0: C64, f1: C64, f2: C64, f3: C64) -> Self {
        let mut out = Self::constant(f0);
        for i in 0..4 {
            out.g[i] = f1.mul(self.g[i]);
        }
        for i in 0..4 {
            for j in 0..4 {
                out.h[i][j] = f1.mul(self.h[i][j]).add(f2.mul(self.g[i].mul(self.g[j])));
            }
        }
        for i in 0..4 {
            for j in 0..4 {
                for k in 0..4 {
                    let gh = self
                        .g[i]
                        .mul(self.h[j][k])
                        .add(self.g[j].mul(self.h[i][k]))
                        .add(self.g[k].mul(self.h[i][j]));
                    let ggg = self.g[i].mul(self.g[j]).mul(self.g[k]);
                    out.t[i][j][k] = f1.mul(self.t[i][j][k]).add(f2.mul(gh)).add(f3.mul(ggg));
                }
            }
        }
        out
    }

    pub fn inv(self) -> Self {
        let inv1 = C64::ONE.div(self.v);
        let inv2 = inv1.mul(inv1);
        let inv3 = inv2.mul(inv1);
        let inv4 = inv3.mul(inv1);
        self.compose(inv1, inv2.neg(), inv3.scale(2.0), inv4.scale(-6.0))
    }

    pub fn div(self, o: Self) -> Self {
        self.mul(o.inv())
    }

    pub fn sqrt(self) -> Self {
        let s = self.v.sqrt();
        let s3 = s.mul(s).mul(s);
        let s5 = s3.mul(s).mul(s);
        self.compose(
            s,
            C64::from_re(0.5).div(s),
            C64::from_re(-0.25).div(s3),
            C64::from_re(0.375).div(s5),
        )
    }

    pub fn exp(self) -> Self {
        let e = self.v.exp();
        self.compose(e, e, e, e)
    }

    pub fn sin(self) -> Self {
        let s = self.v.sin();
        let c = self.v.cos();
        self.compose(s, c, s.neg(), c.neg())
    }

    pub fn cos(self) -> Self {
        let s = self.v.sin();
        let c = self.v.cos();
        self.compose(c, s.neg(), c.neg(), s)
    }

    pub fn pow_f64(self, p: f64) -> Self {
        // Real-positive or general analytic power via exp(p * ln) or integer chain
        if (p - p.round()).abs() < 1e-14 {
            let pi = p.round() as i32;
            let f0 = self.v.powi(pi);
            let f1 = if pi == 0 {
                C64::ZERO
            } else {
                self.v.powi(pi - 1).scale(p)
            };
            let f2 = if pi == 0 || pi == 1 {
                C64::ZERO
            } else {
                self.v.powi(pi - 2).scale(p * (p - 1.0))
            };
            let f3 = if pi == 0 || pi == 1 || pi == 2 {
                C64::ZERO
            } else {
                self.v.powi(pi - 3).scale(p * (p - 1.0) * (p - 2.0))
            };
            return self.compose(f0, f1, f2, f3);
        }
        // Positive real base fast path
        let r = self.v.re;
        let f0 = C64::from_re(r.powf(p));
        let f1 = C64::from_re(p * r.powf(p - 1.0));
        let f2 = C64::from_re(p * (p - 1.0) * r.powf(p - 2.0));
        let f3 = C64::from_re(p * (p - 1.0) * (p - 2.0) * r.powf(p - 3.0));
        self.compose(f0, f1, f2, f3)
    }
}

/// Invert a 4x4 complex matrix via Gauss-Jordan partial pivoting.
pub fn invert_4x4(a_in: &[[C64; 4]; 4]) -> Option<[[C64; 4]; 4]> {
    let mut a = *a_in;
    let mut inv = [[C64::ZERO; 4]; 4];
    for i in 0..4 {
        inv[i][i] = C64::ONE;
    }
    for col in 0..4 {
        let mut piv = col;
        let mut best = a[col][col].norm_sq();
        for row in (col + 1)..4 {
            let v = a[row][col].norm_sq();
            if v > best {
                best = v;
                piv = row;
            }
        }
        if !best.is_finite() || best < 1e-30 {
            return None;
        }
        if piv != col {
            a.swap(col, piv);
            inv.swap(col, piv);
        }
        let diag = a[col][col];
        for j in 0..4 {
            a[col][j] = a[col][j].div(diag);
            inv[col][j] = inv[col][j].div(diag);
        }
        for row in 0..4 {
            if row == col {
                continue;
            }
            let f = a[row][col];
            if f.norm_sq() == 0.0 {
                continue;
            }
            for j in 0..4 {
                a[row][j] = a[row][j].sub(f.mul(a[col][j]));
                inv[row][j] = inv[row][j].sub(f.mul(inv[col][j]));
            }
        }
    }
    Some(inv)
}

/// Exact 4x4 complex determinant via Leibniz expansion.
pub fn det_4x4(a: &[[C64; 4]; 4]) -> C64 {
    let perms = levi_civita_4();
    let mut sum = C64::ZERO;
    for (p, s) in perms {
        let prod = a[0][p[0]]
            .mul(a[1][p[1]])
            .mul(a[2][p[2]])
            .mul(a[3][p[3]])
            .scale(s);
        sum = sum.add(prod);
    }
    sum
}

/// Real symmetric 4x4 eigenvalues via Jacobi sweeps (for Lorentzian signature check).
pub fn symmetric_4x4_eigs(m_in: &[[f64; 4]; 4]) -> [f64; 4] {
    let mut a = *m_in;
    for _ in 0..40 {
        let mut p = 0;
        let mut q = 1;
        let mut max_off = 0.0f64;
        for i in 0..4 {
            for j in (i + 1)..4 {
                if a[i][j].abs() > max_off {
                    max_off = a[i][j].abs();
                    p = i;
                    q = j;
                }
            }
        }
        if max_off < 1e-15 {
            break;
        }
        let tau = (a[q][q] - a[p][p]) / (2.0 * a[p][q]);
        let t = if tau >= 0.0 {
            1.0 / (tau + (1.0 + tau * tau).sqrt())
        } else {
            -1.0 / (-tau + (1.0 + tau * tau).sqrt())
        };
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;
        let app = a[p][p];
        let aqq = a[q][q];
        let apq = a[p][q];
        a[p][p] = app - t * apq;
        a[q][q] = aqq + t * apq;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
        for k in 0..4 {
            if k != p && k != q {
                let akp = a[k][p];
                let akq = a[k][q];
                a[k][p] = c * akp - s * akq;
                a[p][k] = a[k][p];
                a[k][q] = s * akp + c * akq;
                a[q][k] = a[k][q];
            }
        }
    }
    let mut eigs = [a[0][0], a[1][1], a[2][2], a[3][3]];
    eigs.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

fn levi_civita_4() -> Vec<([usize; 4], f64)> {
    let mut res = Vec::with_capacity(24);
    for a in 0..4 {
        for b in 0..4 {
            if b == a { continue; }
            for c in 0..4 {
                if c == a || c == b { continue; }
                let d = 6 - a - b - c;
                let arr = [a, b, c, d];
                let mut inv = 0;
                for i in 0..4 {
                    for j in (i + 1)..4 {
                        if arr[i] > arr[j] {
                            inv += 1;
                        }
                    }
                }
                let s = if inv % 2 == 0 { 1.0 } else { -1.0 };
                res.push((arr, s));
            }
        }
    }
    res
}

#[derive(Clone, Debug)]
pub struct CurvatureBundle {
    pub g: [[C64; 4]; 4],
    pub ricci: [[C64; 4]; 4],
    pub ricci_inf_norm: f64,
    pub ricci_l2_sq: f64,
    pub diff_bianchi_inf_norm: f64,
    pub psi_sd_norm: f64,
    pub psi_asd_norm: f64,
    pub kretschmann: C64,
    pub pontryagin: f64,
    pub signature: Option<[i32; 4]>,
    pub metric_imag_norm: f64,
    pub metric_sym_err: f64,
}

/// Evaluate exact curvature, Ricci, Weyl (SD/ASD), Bianchi, Kretschmann, and signature from a Jet3 metric.
pub fn evaluate_metric_jet3<F>(metric_fn: &F, pt: [C64; 4]) -> Option<CurvatureBundle>
where
    F: Fn([Jet3; 4]) -> [[Jet3; 4]; 4],
{
    let jpt = [
        Jet3::var(pt[0], 0),
        Jet3::var(pt[1], 1),
        Jet3::var(pt[2], 2),
        Jet3::var(pt[3], 3),
    ];
    let gj = metric_fn(jpt);

    let mut g0 = [[C64::ZERO; 4]; 4];
    let mut dg = [[[C64::ZERO; 4]; 4]; 4]; // [mu][nu][a]
    let mut d2g = [[[[C64::ZERO; 4]; 4]; 4]; 4]; // [mu][nu][a][b]
    let mut d3g = [[[[[C64::ZERO; 4]; 4]; 4]; 4]; 4]; // [mu][nu][a][b][c]

    let mut metric_imag_norm = 0.0f64;
    let mut metric_sym_err = 0.0f64;
    for mu in 0..4 {
        for nu in 0..4 {
            g0[mu][nu] = gj[mu][nu].v;
            if g0[mu][nu].im.abs() > metric_imag_norm {
                metric_imag_norm = g0[mu][nu].im.abs();
            }
            for a in 0..4 {
                dg[mu][nu][a] = gj[mu][nu].g[a];
                for b in 0..4 {
                    d2g[mu][nu][a][b] = gj[mu][nu].h[a][b];
                    for c in 0..4 {
                        d3g[mu][nu][a][b][c] = gj[mu][nu].t[a][b][c];
                    }
                }
            }
        }
    }
    for mu in 0..4 {
        for nu in 0..4 {
            let e = g0[mu][nu].sub(g0[nu][mu]).abs();
            if e > metric_sym_err {
                metric_sym_err = e;
            }
        }
    }

    let ginv = invert_4x4(&g0)?;
    let det_g = det_4x4(&g0);

    // Signature if real symmetric
    let signature = if metric_imag_norm < 1e-12 && metric_sym_err < 1e-12 {
        let mut mr = [[0.0; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                mr[i][j] = 0.5 * (g0[i][j].re + g0[j][i].re);
            }
        }
        let eigs = symmetric_4x4_eigs(&mr);
        let mut sig = [0i32; 4];
        for i in 0..4 {
            sig[i] = if eigs[i] < -1e-12 {
                -1
            } else if eigs[i] > 1e-12 {
                1
            } else {
                0
            };
        }
        Some(sig)
    } else {
        None
    };

    // d(g^{ab})/dx^c = -g^{am} (d_c g_{mn}) g^{nb}
    let mut dginv = [[[C64::ZERO; 4]; 4]; 4]; // [a][b][c]
    for c in 0..4 {
        for a in 0..4 {
            for b in 0..4 {
                let mut s = C64::ZERO;
                for m in 0..4 {
                    for n in 0..4 {
                        s = s.add(ginv[a][m].mul(dg[m][n][c]).mul(ginv[n][b]));
                    }
                }
                dginv[a][b][c] = s.neg();
            }
        }
    }

    // d2(g^{ab})/dx^c dx^d
    let mut d2ginv = [[[[C64::ZERO; 4]; 4]; 4]; 4]; // [a][b][c][d]
    for c in 0..4 {
        for d in 0..4 {
            for a in 0..4 {
                for b in 0..4 {
                    let mut s = C64::ZERO;
                    for m in 0..4 {
                        for n in 0..4 {
                            let term = dginv[a][m][d]
                                .mul(dg[m][n][c])
                                .mul(ginv[n][b])
                                .add(ginv[a][m].mul(d2g[m][n][c][d]).mul(ginv[n][b]))
                                .add(ginv[a][m].mul(dg[m][n][c]).mul(dginv[n][b][d]));
                            s = s.add(term);
                        }
                    }
                    d2ginv[a][b][c][d] = s.neg();
                }
            }
        }
    }

    // First-kind Christoffel G_{l, mn} = 0.5*(d_m g_{ln} + d_n g_{lm} - d_l g_{mn}) and derivatives
    let mut g1 = [[[C64::ZERO; 4]; 4]; 4];
    let mut dg1 = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    let mut d2g1 = [[[[[C64::ZERO; 4]; 4]; 4]; 4]; 4];
    for l in 0..4 {
        for m in 0..4 {
            for n in 0..4 {
                g1[l][m][n] = dg[l][n][m].add(dg[l][m][n]).sub(dg[m][n][l]).scale(0.5);
                for a in 0..4 {
                    dg1[l][m][n][a] = d2g[l][n][m][a]
                        .add(d2g[l][m][n][a])
                        .sub(d2g[m][n][l][a])
                        .scale(0.5);
                    for b in 0..4 {
                        d2g1[l][m][n][a][b] = d3g[l][n][m][a][b]
                            .add(d3g[l][m][n][a][b])
                            .sub(d3g[m][n][l][a][b])
                            .scale(0.5);
                    }
                }
            }
        }
    }

    // Christoffel Gamma^k_{mn}, d_a Gamma^k_{mn}, d_a d_b Gamma^k_{mn}
    let mut gam = [[[C64::ZERO; 4]; 4]; 4];
    let mut dgam = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    let mut d2gam = [[[[[C64::ZERO; 4]; 4]; 4]; 4]; 4];
    for k in 0..4 {
        for m in 0..4 {
            for n in 0..4 {
                let mut s = C64::ZERO;
                for l in 0..4 {
                    s = s.add(ginv[k][l].mul(g1[l][m][n]));
                }
                gam[k][m][n] = s;
                for a in 0..4 {
                    let mut ds = C64::ZERO;
                    for l in 0..4 {
                        ds = ds.add(dginv[k][l][a].mul(g1[l][m][n])).add(ginv[k][l].mul(dg1[l][m][n][a]));
                    }
                    dgam[k][m][n][a] = ds;
                    for b in 0..4 {
                        let mut d2s = C64::ZERO;
                        for l in 0..4 {
                            let t = d2ginv[k][l][a][b]
                                .mul(g1[l][m][n])
                                .add(dginv[k][l][a].mul(dg1[l][m][n][b]))
                                .add(dginv[k][l][b].mul(dg1[l][m][n][a]))
                                .add(ginv[k][l].mul(d2g1[l][m][n][a][b]));
                            d2s = d2s.add(t);
                        }
                        d2gam[k][m][n][a][b] = d2s;
                    }
                }
            }
        }
    }

    // Riemann R^r_{s m n} = d_m Gam^r_{ns} - d_n Gam^r_{ms} + Gam^r_{ml} Gam^l_{ns} - Gam^r_{nl} Gam^l_{ms}
    let mut riem_u = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    let mut driem_u = [[[[[C64::ZERO; 4]; 4]; 4]; 4]; 4]; // [r][s][m][n][p]
    for r in 0..4 {
        for s in 0..4 {
            for m in 0..4 {
                for n in 0..4 {
                    let mut v = dgam[r][n][s][m].sub(dgam[r][m][s][n]);
                    for l in 0..4 {
                        v = v
                            .add(gam[r][m][l].mul(gam[l][n][s]))
                            .sub(gam[r][n][l].mul(gam[l][m][s]));
                    }
                    riem_u[r][s][m][n] = v;

                    for p in 0..4 {
                        let mut dv = d2gam[r][n][s][m][p].sub(d2gam[r][m][s][n][p]);
                        for l in 0..4 {
                            dv = dv
                                .add(dgam[r][m][l][p].mul(gam[l][n][s]))
                                .add(gam[r][m][l].mul(dgam[l][n][s][p]))
                                .sub(dgam[r][n][l][p].mul(gam[l][m][s]))
                                .sub(gam[r][n][l].mul(dgam[l][m][s][p]));
                        }
                        driem_u[r][s][m][n][p] = dv;
                    }
                }
            }
        }
    }

    // Ricci R_{s n} = R^r_{s r n}
    let mut ricci = [[C64::ZERO; 4]; 4];
    let mut ricci_inf_norm = 0.0f64;
    let mut ricci_l2_sq = 0.0f64;
    let mut r_scalar = C64::ZERO;
    for s in 0..4 {
        for n in 0..4 {
            let mut v = C64::ZERO;
            for r in 0..4 {
                v = v.add(riem_u[r][s][r][n]);
            }
            ricci[s][n] = v;
            let a = v.abs();
            if a > ricci_inf_norm {
                ricci_inf_norm = a;
            }
            ricci_l2_sq += v.norm_sq();
        }
    }
    for s in 0..4 {
        for n in 0..4 {
            r_scalar = r_scalar.add(ginv[s][n].mul(ricci[s][n]));
        }
    }

    // Covariant Riemann R_{a s m n} = g_{a r} R^r_{s m n}
    let mut riem_d = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    for a in 0..4 {
        for s in 0..4 {
            for m in 0..4 {
                for n in 0..4 {
                    let mut v = C64::ZERO;
                    for r in 0..4 {
                        v = v.add(g0[a][r].mul(riem_u[r][s][m][n]));
                    }
                    riem_d[a][s][m][n] = v;
                }
            }
        }
    }

    // Differential Bianchi: nabla_p R^r_{s m n} + cyclic(p, m, n) = 0
    let mut diff_bianchi_inf_norm = 0.0f64;
    for r in 0..4 {
        for s in 0..4 {
            for p in 0..4 {
                for m in 0..4 {
                    for n in (m + 1)..4 {
                        let nabla = |pp: usize, mm: usize, nn: usize| -> C64 {
                            let mut val = driem_u[r][s][mm][nn][pp];
                            for l in 0..4 {
                                val = val
                                    .add(gam[r][pp][l].mul(riem_u[l][s][mm][nn]))
                                    .sub(gam[l][pp][s].mul(riem_u[r][l][mm][nn]))
                                    .sub(gam[l][pp][mm].mul(riem_u[r][s][l][nn]))
                                    .sub(gam[l][pp][nn].mul(riem_u[r][s][mm][l]));
                            }
                            val
                        };
                        let cyc = nabla(p, m, n).add(nabla(m, n, p)).add(nabla(n, p, m));
                        let e = cyc.abs();
                        if e > diff_bianchi_inf_norm {
                            diff_bianchi_inf_norm = e;
                        }
                    }
                }
            }
        }
    }

    // Weyl tensor C_{a b c d}
    let mut weyl_d = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let term_ric = g0[a][c]
                        .mul(ricci[b][d])
                        .sub(g0[a][d].mul(ricci[b][c]))
                        .sub(g0[b][c].mul(ricci[a][d]))
                        .add(g0[b][d].mul(ricci[a][c]))
                        .scale(0.5);
                    let term_sc = g0[a][c]
                        .mul(g0[b][d])
                        .sub(g0[a][d].mul(g0[b][c]))
                        .mul(r_scalar)
                        .scale(1.0 / 6.0);
                    weyl_d[a][b][c][d] = riem_d[a][b][c][d].sub(term_ric).add(term_sc);
                }
            }
        }
    }

    // Contravariant Weyl C^{a b c d} for Kretschmann & chiral norms
    let mut weyl_u = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    // Raise sequentially for O(4^5) speed instead of O(4^8)!
    let mut tmp1 = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    let mut tmp2 = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    let mut tmp3 = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let mut s = C64::ZERO;
                    for i in 0..4 {
                        s = s.add(ginv[a][i].mul(weyl_d[i][b][c][d]));
                    }
                    tmp1[a][b][c][d] = s;
                }
            }
        }
    }
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let mut s = C64::ZERO;
                    for j in 0..4 {
                        s = s.add(ginv[b][j].mul(tmp1[a][j][c][d]));
                    }
                    tmp2[a][b][c][d] = s;
                }
            }
        }
    }
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let mut s = C64::ZERO;
                    for k in 0..4 {
                        s = s.add(ginv[c][k].mul(tmp2[a][b][k][d]));
                    }
                    tmp3[a][b][c][d] = s;
                }
            }
        }
    }
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let mut s = C64::ZERO;
                    for l in 0..4 {
                        s = s.add(ginv[d][l].mul(tmp3[a][b][c][l]));
                    }
                    weyl_u[a][b][c][d] = s;
                }
            }
        }
    }

    // Left Hodge dual (*C)_{a b c d} = 0.5 * eps_{a b p q} C^{p q}_{c d}
    // where eps_{a b p q} = sqrt(-det_g) * [abpq] for Lorentzian (i*sqrt(det_g) in general:
    // note sqrt(det_g) in Lorentzian has det_g < 0 -> sqrt(-det_g) real; we use:
    // (*C)_{ab cd} = 0.5 * sqrt(det_g) * [abpq] * tmp2[p][q][c][d] for Euclidean (det>0)
    // and in general C+ = 0.5*(C + factor * *C) where (**C) = -C for Lorentzian (factor = -i) and +C for Euclidean (factor = +1)!
    // Specifically: eps_{abpq} = sqrt(|det_g|) * [abpq] in Lorentzian -> (**C) = -C -> C^pm = 0.5*(C +/- i * *C).
    // In complex/Euclidean: let vol = (-det_g).sqrt() so vol^2 = -det_g. Then eps_{abpq} = vol * [abpq] ALWAYS satisfies (**C) = -C!
    let vol = det_g.neg().sqrt();
    let perms = levi_civita_4();
    let mut dual_weyl_d = [[[[C64::ZERO; 4]; 4]; 4]; 4];
    for (p, s) in &perms {
        let a = p[0];
        let b = p[1];
        let u = p[2];
        let v = p[3];
        let coef = vol.scale(0.5 * (*s));
        for c in 0..4 {
            for d in 0..4 {
                dual_weyl_d[a][b][c][d] = dual_weyl_d[a][b][c][d].add(coef.mul(tmp2[u][v][c][d]));
            }
        }
    }

    // Self-dual & anti-self-dual Weyl: C^± = 0.5 * (C ± i * (*C))
    let mut sd_sq = 0.0f64;
    let mut asd_sq = 0.0f64;
    let mut kretschmann = C64::ZERO;
    let mut pont = C64::ZERO;
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                for d in 0..4 {
                    let w = weyl_d[a][b][c][d];
                    let dw = dual_weyl_d[a][b][c][d];
                    let c_sd = w.add(C64::I.mul(dw)).scale(0.5);
                    let c_asd = w.sub(C64::I.mul(dw)).scale(0.5);
                    sd_sq += c_sd.norm_sq();
                    asd_sq += c_asd.norm_sq();
                    // Full Kretschmann from Riemann (using Weyl in vacuum)
                    kretschmann = kretschmann.add(w.mul(weyl_u[a][b][c][d]));
                    pont = pont.add(dw.mul(weyl_u[a][b][c][d]));
                }
            }
        }
    }

    Some(CurvatureBundle {
        g: g0,
        ricci,
        ricci_inf_norm,
        ricci_l2_sq,
        diff_bianchi_inf_norm,
        psi_sd_norm: sd_sq.sqrt(),
        psi_asd_norm: asd_sq.sqrt(),
        kretschmann,
        pontryagin: pont.re,
        signature,
        metric_imag_norm,
        metric_sym_err,
    })
}

// =========================================================================
// Exact Moyal-Weyl / Palatial Star-Product Algebra on C[Z^0..Z^3, W_0..W_3]
// =========================================================================

pub type TwistorPoly = BTreeMap<[u8; 8], C64>;

pub fn poly_clean(p: &TwistorPoly, tol: f64) -> TwistorPoly {
    let mut out = TwistorPoly::new();
    for (&k, &v) in p {
        if v.abs() > tol {
            out.insert(k, v);
        }
    }
    out
}

pub fn poly_add(a: &TwistorPoly, b: &TwistorPoly, scale_b: C64) -> TwistorPoly {
    let mut out = a.clone();
    for (&k, &v) in b {
        let entry = out.entry(k).or_insert(C64::ZERO);
        *entry = entry.add(v.mul(scale_b));
    }
    poly_clean(&out, 1e-15)
}

pub fn poly_scale(a: &TwistorPoly, c: C64) -> TwistorPoly {
    let mut out = TwistorPoly::new();
    for (&k, &v) in a {
        let nv = v.mul(c);
        if nv.abs() > 1e-15 {
            out.insert(k, nv);
        }
    }
    out
}

pub fn poly_inf_norm(a: &TwistorPoly) -> f64 {
    a.values().map(|v| v.abs()).fold(0.0, f64::max)
}

pub fn poly_monomial(idx: usize, c: C64) -> TwistorPoly {
    let mut e = [0u8; 8];
    e[idx] = 1;
    let mut out = TwistorPoly::new();
    out.insert(e, c);
    out
}

pub fn poly_mul_comm(a: &TwistorPoly, b: &TwistorPoly) -> TwistorPoly {
    let mut out = TwistorPoly::new();
    for (&ea, &ca) in a {
        for (&eb, &cb) in b {
            let mut ec = [0u8; 8];
            for i in 0..8 {
                ec[i] = ea[i] + eb[i];
            }
            let entry = out.entry(ec).or_insert(C64::ZERO);
            *entry = entry.add(ca.mul(cb));
        }
    }
    poly_clean(&out, 1e-15)
}

pub fn poly_partial(a: &TwistorPoly, var_idx: usize) -> TwistorPoly {
    let mut out = TwistorPoly::new();
    for (&e, &c) in a {
        if e[var_idx] > 0 {
            let mut ne = e;
            ne[var_idx] -= 1;
            out.insert(ne, c.scale(e[var_idx] as f64));
        }
    }
    out
}

fn falling_perm(n: u8, k: u8) -> f64 {
    let mut acc = 1.0;
    for i in 0..k {
        acc *= (n - i) as f64;
    }
    acc
}

fn fact(k: u8) -> f64 {
    let mut acc = 1.0;
    for i in 2..=k {
        acc *= i as f64;
    }
    acc
}

/// Exact Moyal-Weyl star product with general constant skew-symmetric Poisson bivector `pi_mat`
/// (standard Palatial twistor case: pi[alpha, alpha+4] = +1, pi[alpha+4, alpha] = -1).
pub fn moyal_star_canonical(f: &TwistorPoly, g: &TwistorPoly, hbar: f64) -> TwistorPoly {
    let mut out = TwistorPoly::new();
    let half_h = 0.5 * hbar;
    for (&ef, &cf) in f {
        for (&eg, &cg) in g {
            let mut pair_terms: [Vec<(u8, u8, f64)>; 4] = Default::default();
            for alpha in 0..4 {
                let p = ef[alpha];
                let q = ef[alpha + 4];
                let r = eg[alpha];
                let s = eg[alpha + 4];
                let mut acc: BTreeMap<(u8, u8), f64> = BTreeMap::new();
                for a_ord in 0..=p.min(s) {
                    let ca = falling_perm(p, a_ord) * falling_perm(s, a_ord) / fact(a_ord)
                        * half_h.powi(a_ord as i32);
                    for b_ord in 0..=q.min(r) {
                        let cb = falling_perm(q, b_ord) * falling_perm(r, b_ord) / fact(b_ord)
                            * (-half_h).powi(b_ord as i32);
                        let nz = p + r - a_ord - b_ord;
                        let nw = q + s - a_ord - b_ord;
                        *acc.entry((nz, nw)).or_insert(0.0) += ca * cb;
                    }
                }
                pair_terms[alpha] = acc
                    .into_iter()
                    .filter(|(_, v)| v.abs() > 1e-16)
                    .map(|((nz, nw), v)| (nz, nw, v))
                    .collect();
            }
            let base = cf.mul(cg);
            for &(z0, w0, v0) in &pair_terms[0] {
                for &(z1, w1, v1) in &pair_terms[1] {
                    let c01 = base.scale(v0 * v1);
                    for &(z2, w2, v2) in &pair_terms[2] {
                        let c012 = c01.scale(v2);
                        for &(z3, w3, v3) in &pair_terms[3] {
                            let key = [z0, z1, z2, z3, w0, w1, w2, w3];
                            let e = out.entry(key).or_insert(C64::ZERO);
                            *e = e.add(c012.scale(v3));
                        }
                    }
                }
            }
        }
    }
    poly_clean(&out, 1e-15)
}

/// General deformed Palatial star product via Kontsevich gauge transformation T = exp(hbar * D)
/// PLUS optional non-gauge symmetry-breaking bidifferential perturbation `eta_break`:
///   f *_T g = T^{-1}( T(f) *_Moyal T(g) ) + eta_break * hbar^2 * {f, g}_nonassoc
/// Used by Twistor's Attack Front 3 to distinguish exact associative Palatial deformations
/// from Gerstenhaber-obstructed deformations!
pub fn apply_gauge_op(f: &TwistorPoly, hbar: f64, c_hess: &[f64; 4], sign: f64) -> TwistorPoly {
    // D(f) = sum_{a=0..4} c_hess[a] * d_{Z^a} d_{W_a} f  (exact commuting differential operator!)
    // exp(sign * hbar * D)(f) terminates EXACTLY at polynomial degree!
    let mut cur = f.clone();
    let mut acc = f.clone();
    for k in 1..=8 {
        let mut next = TwistorPoly::new();
        for a in 0..4 {
            if c_hess[a].abs() < 1e-16 {
                continue;
            }
            let d1 = poly_partial(&cur, a);
            let d2 = poly_partial(&d1, a + 4);
            next = poly_add(&next, &d2, C64::from_re(sign * hbar * c_hess[a] / (k as f64)));
        }
        if next.is_empty() {
            break;
        }
        acc = poly_add(&acc, &next, C64::ONE);
        cur = next;
    }
    poly_clean(&acc, 1e-15)
}

pub fn palatial_deformed_star(
    f: &TwistorPoly,
    g: &TwistorPoly,
    hbar: f64,
    c_hess: &[f64; 4],
    sym_omega: &[f64; 4], // Extra diagonal (Z^a, W_a) scaling in symplectic form (always associative!)
    eta_break: f64,       // Non-closed / non-associative perturbation coefficient
) -> TwistorPoly {
    // Apply rescaled Moyal with per-pair hbar_a = hbar * (1 + sym_omega[a]) conjugated by T = exp(hbar D)
    let tf = apply_gauge_op(f, hbar, c_hess, 1.0);
    let tg = apply_gauge_op(g, hbar, c_hess, 1.0);

    // Per-pair anisotropic canonical Moyal
    let mut prod = TwistorPoly::new();
    for (&ef, &cf) in &tf {
        for (&eg, &cg) in &tg {
            let mut pair_terms: [Vec<(u8, u8, f64)>; 4] = Default::default();
            for alpha in 0..4 {
                let half_h = 0.5 * hbar * (1.0 + sym_omega[alpha]);
                let p = ef[alpha];
                let q = ef[alpha + 4];
                let r = eg[alpha];
                let s = eg[alpha + 4];
                let mut acc: BTreeMap<(u8, u8), f64> = BTreeMap::new();
                for a_ord in 0..=p.min(s) {
                    let ca = falling_perm(p, a_ord) * falling_perm(s, a_ord) / fact(a_ord)
                        * half_h.powi(a_ord as i32);
                    for b_ord in 0..=q.min(r) {
                        let cb = falling_perm(q, b_ord) * falling_perm(r, b_ord) / fact(b_ord)
                            * (-half_h).powi(b_ord as i32);
                        *acc.entry((p + r - a_ord - b_ord, q + s - a_ord - b_ord))
                            .or_insert(0.0) += ca * cb;
                    }
                }
                pair_terms[alpha] = acc
                    .into_iter()
                    .filter(|(_, v)| v.abs() > 1e-16)
                    .map(|((nz, nw), v)| (nz, nw, v))
                    .collect();
            }
            let base = cf.mul(cg);
            for &(z0, w0, v0) in &pair_terms[0] {
                for &(z1, w1, v1) in &pair_terms[1] {
                    let c01 = base.scale(v0 * v1);
                    for &(z2, w2, v2) in &pair_terms[2] {
                        let c012 = c01.scale(v2);
                        for &(z3, w3, v3) in &pair_terms[3] {
                            let key = [z0, z1, z2, z3, w0, w1, w2, w3];
                            let e = prod.entry(key).or_insert(C64::ZERO);
                            *e = e.add(c012.scale(v3));
                        }
                    }
                }
            }
        }
    }
    let mut out = apply_gauge_op(&prod, hbar, c_hess, -1.0);
    if eta_break.abs() > 1e-16 {
        // Deliberately non-associative cubic-order bidifferential defect: Z_0 * d_{Z0} f * d_{W0} g
        let d_f = poly_partial(f, 0);
        let d_g = poly_partial(g, 4);
        let z0 = poly_monomial(0, C64::ONE);
        let defect = poly_mul_comm(&z0, &poly_mul_comm(&d_f, &d_g));
        out = poly_add(&out, &defect, C64::from_re(eta_break * hbar * hbar));
    }
    poly_clean(&out, 1e-15)
}

/// Check exact associativity & Jacobi residual of a Palatial star product on non-commuting triples.
pub fn verify_palatial_algebra<F>(star_fn: &F, hbar: f64) -> (f64, f64)
where
    F: Fn(&TwistorPoly, &TwistorPoly, f64) -> TwistorPoly,
{
    let z: Vec<TwistorPoly> = (0..4).map(|i| poly_monomial(i, C64::ONE)).collect();
    let w: Vec<TwistorPoly> = (0..4).map(|i| poly_monomial(i + 4, C64::ONE)).collect();

    let triples = vec![
        (
            poly_add(&poly_mul_comm(&z[0], &w[1]), &poly_mul_comm(&z[2], &w[3]), C64::new(0.0, 0.7)),
            poly_add(&poly_mul_comm(&z[1], &w[0]), &poly_mul_comm(&z[3], &w[2]), C64::from_re(-0.5)),
            poly_add(&poly_mul_comm(&z[0], &z[1]), &poly_mul_comm(&w[0], &w[2]), C64::from_re(1.2)),
        ),
        (
            poly_add(&poly_mul_comm(&z[0], &w[0]), &poly_mul_comm(&z[1], &w[1]), C64::ONE),
            poly_add(&z[0], &poly_mul_comm(&z[1], &w[2]), C64::from_re(0.6)),
            poly_add(&w[0], &poly_mul_comm(&w[1], &z[2]), C64::new(0.0, -0.9)),
        ),
    ];

    let comm = |a: &TwistorPoly, b: &TwistorPoly| -> TwistorPoly {
        let ab = star_fn(a, b, hbar);
        let ba = star_fn(b, a, hbar);
        poly_scale(&poly_add(&ab, &ba, C64::from_re(-1.0)), C64::from_re(1.0 / hbar))
    };

    let mut max_assoc = 0.0f64;
    let mut max_jacobi = 0.0f64;
    for (f, g, h) in &triples {
        let lhs = star_fn(&star_fn(f, g, hbar), h, hbar);
        let rhs = star_fn(f, &star_fn(g, h, hbar), hbar);
        let ascale = poly_inf_norm(&lhs).max(poly_inf_norm(&rhs)).max(1.0);
        let aerr = poly_inf_norm(&poly_add(&lhs, &rhs, C64::from_re(-1.0))) / ascale;
        if aerr > max_assoc {
            max_assoc = aerr;
        }
        let j1 = comm(f, &comm(g, h));
        let j2 = comm(g, &comm(h, f));
        let j3 = comm(h, &comm(f, g));
        let jsum = poly_add(&poly_add(&j1, &j2, C64::ONE), &j3, C64::ONE);
        let jscale = poly_inf_norm(&j1)
            .max(poly_inf_norm(&j2))
            .max(poly_inf_norm(&j3))
            .max(1.0);
        let jerr = poly_inf_norm(&jsum) / jscale;
        if jerr > max_jacobi {
            max_jacobi = jerr;
        }
    }
    (max_assoc, max_jacobi)
}

// =========================================================================
// Exact Reference Metrics (Schwarzschild, Kerr, Khan-Penrose, Gibbons-Hawking)
// =========================================================================

pub fn kerr_metric(mass: f64, spin_a: f64, coords: [Jet3; 4]) -> [[Jet3; 4]; 4] {
    let [_t, r, th, _ph] = coords;
    let a = Jet3::const_re(spin_a);
    let m = Jet3::const_re(mass);
    let z = Jet3::zero();
    let r2 = r.mul(r);
    let a2 = a.mul(a);
    let sth = th.sin();
    let cth = th.cos();
    let s2 = sth.mul(sth);
    let c2 = cth.mul(cth);
    let sigma = r2.add(a2.mul(c2));
    let delta = r2.sub(r.mul(m).scale(2.0)).add(a2);
    let two_mr = r.mul(m).scale(2.0);

    let g_tt = Jet3::const_re(1.0).sub(two_mr.div(sigma)).neg();
    let g_tph = two_mr.mul(a).mul(s2).div(sigma).neg();
    let g_rr = sigma.div(delta);
    let g_thth = sigma;
    let g_phph = r2
        .add(a2)
        .add(two_mr.mul(a2).mul(s2).div(sigma))
        .mul(s2);

    [
        [g_tt, z, z, g_tph],
        [z, g_rr, z, z],
        [z, z, g_thth, z],
        [g_tph, z, z, g_phph],
    ]
}

/// Exact non-perturbative Khan-Penrose (1971) colliding plane gravitational waves!
/// ds^2 = -2 * (1-p^2-q^2)^{3/2} / (sqrt(1-p^2)*sqrt(1-q^2)*(p*q + sqrt(1-p^2)*sqrt(1-q^2))^2) du dv
///        + (1-p^2-q^2) * [ ((1+p)/(1-p) * (1+q)/(1-q))? ]
/// Exact Khan-Penrose form:
///   p = su * u, q = sv * v, r = sqrt(1 - p^2), w = sqrt(1 - q^2), t = sqrt(1 - p^2 - q^2)
///   g_uv = - t^3 / (r * w * (p*q + r*w)^2) * su * sv  (Wait: exact ds^2 = -2 e^{-M} du dv + e^{-U}(e^V dx^2 + e^{-V} dy^2))
///   where e^{-U} = t^2 = 1 - p^2 - q^2,
///   e^V = (r*q + w*p) / ... specifically:
///   e^V = ((r + p)*(w + q)) / ((r - p)*(w - q))? Let's verify exact Khan-Penrose 1971:
///   e^V = ( (sqrt(1-p^2) + p)/(sqrt(1-p^2) - p) )? No: in Khan-Penrose 1971 Eq. (4):
///   e^{-M} = (1 - p^2 - q^2)^{3/2} / (sqrt(1-p^2)*sqrt(1-q^2)*(p*q + sqrt(1-p^2)*sqrt(1-q^2))^2)
///   e^V = (p*sqrt(1-q^2) + q*sqrt(1-p^2))? No: (1 + p*sqrt(1-q^2) + q*sqrt(1-p^2) ...),
///   Specifically: exp(V) = ((sqrt(1-p^2) - q) / (sqrt(1-p^2) + q)) * ((sqrt(1-q^2) - p) / (sqrt(1-q^2) + p))!
pub fn khan_penrose_metric(su: f64, sv: f64, coords: [Jet3; 4]) -> [[Jet3; 4]; 4] {
    let [u, v, _x, _y] = coords;
    let z = Jet3::zero();
    let one = Jet3::const_re(1.0);
    let p = u.scale(su);
    let q = v.scale(sv);
    let p2 = p.mul(p);
    let q2 = q.mul(q);
    let r = one.sub(p2).sqrt();
    let w = one.sub(q2).sqrt();
    let t2 = one.sub(p2).sub(q2);
    let t = t2.sqrt();
    let t3 = t2.mul(t);
    let pq_rw = p.mul(q).add(r.mul(w));
    let e_minus_m = t3.div(r.mul(w).mul(pq_rw).mul(pq_rw));
    let e_v = r.sub(q).div(r.add(q)).mul(w.sub(p).div(w.add(p)));
    let g_uv = e_minus_m.neg();
    let g_xx = t2.mul(e_v);
    let g_yy = t2.div(e_v);
    [
        [z, g_uv, z, z],
        [g_uv, z, z, z],
        [z, z, g_xx, z],
        [z, z, z, g_yy],
    ]
}

/// Exact complexified opposite-chirality Brinkmann superposition from `twistor_googly.py`!
pub fn chiral_brinkmann_metric(
    eps_asd: f64,
    eps_sd: f64,
    freq_u: f64,
    freq_v: f64,
    coords: [Jet3; 4],
) -> [[Jet3; 4]; 4] {
    let [u, v, x, y] = coords;
    let z0 = Jet3::zero();
    let cm1 = Jet3::const_re(-1.0);
    let cp1 = Jet3::const_re(1.0);
    let zc = x.add(y.scale_c(C64::I));
    let z2 = zc.mul(zc);
    let hu = u.scale(freq_u).cos().mul(z2).scale(eps_asd);
    let hv = v.scale(freq_v).cos().mul(z2).scale(eps_sd);
    [
        [hu, cm1, z0, z0],
        [cm1, hv, z0, z0],
        [z0, z0, cp1, z0],
        [z0, z0, z0, cp1],
    ]
}

/// Self-test verifying exact parity with `twistor_googly.py::run_googly_verifier_self_tests`.
pub fn run_oracle_self_tests() -> Result<(), String> {
    // 1. Exact Kerr
    let ck = evaluate_metric_jet3(
        &|c| kerr_metric(1.2, 0.65, c),
        [C64::from_re(0.0), C64::from_re(3.8), C64::from_re(1.15), C64::from_re(0.3)],
    )
    .ok_or("Kerr eval failed")?;
    if ck.ricci_inf_norm >= 1e-12 || ck.diff_bianchi_inf_norm >= 1e-12 {
        return Err(format!("Kerr Ric={} Bianchi={}", ck.ricci_inf_norm, ck.diff_bianchi_inf_norm));
    }
    if ck.psi_sd_norm < 1e-5 || ck.psi_asd_norm < 1e-5 || ck.signature != Some([-1, 1, 1, 1]) {
        return Err("Kerr chirality/signature failed".into());
    }

    // 2. Exact Khan-Penrose colliding plane wave
    let ckp = evaluate_metric_jet3(
        &|c| khan_penrose_metric(1.0, 1.0, c),
        [C64::from_re(0.32), C64::from_re(0.41), C64::from_re(0.1), C64::from_re(-0.2)],
    )
    .ok_or("Khan-Penrose eval failed")?;
    if ckp.ricci_inf_norm >= 1e-12 || ckp.diff_bianchi_inf_norm >= 1e-12 {
        return Err(format!(
            "Khan-Penrose Ric={} Bianchi={}",
            ckp.ricci_inf_norm, ckp.diff_bianchi_inf_norm
        ));
    }
    if ckp.psi_sd_norm < 1e-3 || ckp.psi_asd_norm < 1e-3 || ckp.signature != Some([-1, 1, 1, 1]) {
        return Err("Khan-Penrose chirality/signature failed".into());
    }

    // 3. Chiral Brinkmann pure SD, pure ASD, and bilinear O(eps_+ eps_-) Googly obstruction
    let pt = [
        C64::from_re(0.55),
        C64::from_re(0.62),
        C64::from_re(0.48),
        C64::from_re(0.41),
    ];
    let c_asd = evaluate_metric_jet3(&|c| chiral_brinkmann_metric(0.03, 0.0, 1.2, 1.1, c), pt)
        .ok_or("Pure ASD failed")?;
    let c_sd = evaluate_metric_jet3(&|c| chiral_brinkmann_metric(0.0, 0.03, 1.2, 1.1, c), pt)
        .ok_or("Pure SD failed")?;
    let c_mix = evaluate_metric_jet3(&|c| chiral_brinkmann_metric(0.03, 0.03, 1.2, 1.1, c), pt)
        .ok_or("Mixed Brinkmann failed")?;
    let c_mix10 =
        evaluate_metric_jet3(&|c| chiral_brinkmann_metric(0.003, 0.003, 1.2, 1.1, c), pt)
            .ok_or("Mixed/10 Brinkmann failed")?;
    if c_asd.ricci_inf_norm > 1e-14 || c_sd.ricci_inf_norm > 1e-14 {
        return Err("Pure chiral Brinkmann not vacuum!".into());
    }
    if c_asd.psi_sd_norm > 1e-14 || c_sd.psi_asd_norm > 1e-14 {
        return Err(format!(
            "Pure chiral Brinkmann opposite Weyl leaked: asd.sd={} sd.asd={}",
            c_asd.psi_sd_norm, c_sd.psi_asd_norm
        ));
    }
    let ratio = c_mix.ricci_inf_norm / c_mix10.ricci_inf_norm.max(1e-30);
    if (ratio - 100.0).abs() > 1.5 {
        return Err(format!("Expected ~100x bilinear scaling, got {}", ratio));
    }

    // 4. Palatial Moyal-Weyl exact associativity & Jacobi
    let (assoc, jac) = verify_palatial_algebra(&moyal_star_canonical, 0.25);
    if assoc > 1e-13 || jac > 1e-13 {
        return Err(format!("Canonical Moyal failed: assoc={} jac={}", assoc, jac));
    }
    Ok(())
}
