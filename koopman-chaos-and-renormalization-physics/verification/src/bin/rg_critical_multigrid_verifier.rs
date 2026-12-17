// Stage 1 (Round 2): Blind Exact Rust Oracle for Non-Perturbative Renormalization Group (RG)
// Fixed Points, Critical Slowing-Down & Scale-Invariant Kadanoff-Wilson Galerkin Multigrid
// at Phase-Transition Criticality (STRICTLY ZERO Twistor Theory).
//
// Compile & run:
//   rustc -O verification/src/bin/rg_critical_multigrid_oracle.rs -o /tmp/rg_critical_multigrid_oracle && /tmp/rg_critical_multigrid_oracle

use std::time::Instant;

/// Periodic 2D 9-point linear operator on an L x L torus (L = 2^k).
/// Stored per cell (i, j) as 9 stencil weights for offsets (di, dj) in {-1, 0, +1}^2:
/// index s = (di + 1) * 3 + (dj + 1).
/// Supports arbitrary spatially heterogeneous phi^4 background mass + exact Galerkin
/// coarse-graining A_{l+1} = P_l^T A_l P_l with ZERO stencil fill-in across all RG scales!
#[derive(Clone)]
struct Stencil9Grid {
    l: usize,
    w: Vec<[f64; 9]>, // len = l * l
}

impl Stencil9Grid {
    #[inline]
    fn idx(&self, i: usize, j: usize) -> usize {
        i * self.l + j
    }

    #[inline]
    fn wrap(c: isize, l: usize) -> usize {
        let li = l as isize;
        let r = c % li;
        (if r < 0 { r + li } else { r }) as usize
    }

    /// Build fine-level 2D Euclidean lattice field operator:
    ///   (A u)_{i,j} = (4 + m^2 + 0.5 * lambda * phi0(i,j)^2) u_{i,j}
    ///                 - u_{i-1,j} - u_{i+1,j} - u_{i,j-1} - u_{i,j+1}
    /// on periodic L x L lattice (a = 1 lattice spacing).
    fn new_phi4_lattice(l: usize, mass_sq: f64, lambda: f64) -> Self {
        let mut w = vec![[0.0_f64; 9]; l * l];
        for i in 0..l {
            for j in 0..l {
                // Smooth deterministic phi^4 background condensate field (0 when lambda == 0)
                let x = 2.0 * std::f64::consts::PI * (i as f64) / (l as f64);
                let y = 2.0 * std::f64::consts::PI * (j as f64) / (l as f64);
                let phi0 = 0.5 * (x.sin() * y.cos()) + 0.25 * (2.0 * x - y).cos();
                let diag = 4.0 + mass_sq + 0.5 * lambda * phi0 * phi0;
                let mut st = [0.0_f64; 9];
                st[4] = diag; // (0, 0)
                st[1] = -1.0; // (-1, 0)
                st[7] = -1.0; // (+1, 0)
                st[3] = -1.0; // (0, -1)
                st[5] = -1.0; // (0, +1)
                w[i * l + j] = st;
            }
        }
        Self { l, w }
    }

    fn apply(&self, u: &[f64], out: &mut [f64]) {
        let l = self.l;
        for i in 0..l {
            let im = if i == 0 { l - 1 } else { i - 1 };
            let ip = if i + 1 == l { 0 } else { i + 1 };
            let row_m = im * l;
            let row_0 = i * l;
            let row_p = ip * l;
            for j in 0..l {
                let jm = if j == 0 { l - 1 } else { j - 1 };
                let jp = if j + 1 == l { 0 } else { j + 1 };
                let st = &self.w[row_0 + j];
                out[row_0 + j] = st[0] * u[row_m + jm]
                    + st[1] * u[row_m + j]
                    + st[2] * u[row_m + jp]
                    + st[3] * u[row_0 + jm]
                    + st[4] * u[row_0 + j]
                    + st[5] * u[row_0 + jp]
                    + st[6] * u[row_p + jm]
                    + st[7] * u[row_p + j]
                    + st[8] * u[row_p + jp];
            }
        }
    }

    /// 4-color Gauss-Seidel smoother (symmetric forward + backward sweep for SPD preconditioner!).
    fn gs_sweep(&self, u: &mut [f64], rhs: &[f64], reverse: bool) {
        let l = self.l;
        let colors: [(usize, usize); 4] = if !reverse {
            [(0, 0), (0, 1), (1, 0), (1, 1)]
        } else {
            [(1, 1), (1, 0), (0, 1), (0, 0)]
        };
        for &(ci, cj) in &colors {
            let mut i = ci;
            while i < l {
                let im = if i == 0 { l - 1 } else { i - 1 };
                let ip = if i + 1 == l { 0 } else { i + 1 };
                let row_m = im * l;
                let row_0 = i * l;
                let row_p = ip * l;
                let mut j = cj;
                while j < l {
                    let jm = if j == 0 { l - 1 } else { j - 1 };
                    let jp = if j + 1 == l { 0 } else { j + 1 };
                    let st = &self.w[row_0 + j];
                    let off = st[0] * u[row_m + jm]
                        + st[1] * u[row_m + j]
                        + st[2] * u[row_m + jp]
                        + st[3] * u[row_0 + jm]
                        + st[5] * u[row_0 + jp]
                        + st[6] * u[row_p + jm]
                        + st[7] * u[row_p + j]
                        + st[8] * u[row_p + jp];
                    u[row_0 + j] = (rhs[row_0 + j] - off) / st[4];
                    j += 2;
                }
                i += 2;
            }
        }
    }

    /// Exact Bilinear Kadanoff-Wilson Prolongation P: (L/2 x L/2) -> (L x L) on periodic torus.
    /// Column weights around coarse node (I, J) at fine node (2I + di, 2J + dj):
    ///   (0,0): 1.0, (+-1,0) & (0,+-1): 0.5, (+-1,+-1): 0.25.
    fn prolong_add(coarse: &[f64], fine: &mut [f64], lc: usize) {
        let lf = lc * 2;
        for ic in 0..lc {
            let if0 = 2 * ic;
            let ifm = if if0 == 0 { lf - 1 } else { if0 - 1 };
            let ifp = if if0 + 1 == lf { 0 } else { if0 + 1 };
            for jc in 0..lc {
                let val = coarse[ic * lc + jc];
                let jf0 = 2 * jc;
                let jfm = if jf0 == 0 { lf - 1 } else { jf0 - 1 };
                let jfp = if jf0 + 1 == lf { 0 } else { jf0 + 1 };
                fine[if0 * lf + jf0] += val;
                fine[ifm * lf + jf0] += 0.5 * val;
                fine[ifp * lf + jf0] += 0.5 * val;
                fine[if0 * lf + jfm] += 0.5 * val;
                fine[if0 * lf + jfp] += 0.5 * val;
                fine[ifm * lf + jfm] += 0.25 * val;
                fine[ifm * lf + jfp] += 0.25 * val;
                fine[ifp * lf + jfm] += 0.25 * val;
                fine[ifp * lf + jfp] += 0.25 * val;
            }
        }
    }

    /// Exact Adjoint Restriction R = P^T: (L x L) -> (L/2 x L/2).
    fn restrict_adjoint(fine: &[f64], coarse: &mut [f64], lc: usize) {
        let lf = lc * 2;
        for ic in 0..lc {
            let if0 = 2 * ic;
            let ifm = if if0 == 0 { lf - 1 } else { if0 - 1 };
            let ifp = if if0 + 1 == lf { 0 } else { if0 + 1 };
            for jc in 0..lc {
                let jf0 = 2 * jc;
                let jfm = if jf0 == 0 { lf - 1 } else { jf0 - 1 };
                let jfp = if jf0 + 1 == lf { 0 } else { jf0 + 1 };
                coarse[ic * lc + jc] = fine[if0 * lf + jf0]
                    + 0.5
                        * (fine[ifm * lf + jf0]
                            + fine[ifp * lf + jf0]
                            + fine[if0 * lf + jfm]
                            + fine[if0 * lf + jfp])
                    + 0.25
                        * (fine[ifm * lf + jfm]
                            + fine[ifm * lf + jfp]
                            + fine[ifp * lf + jfm]
                            + fine[ifp * lf + jfp]);
            }
        }
    }

    /// Exact Algebraic Galerkin Coarse-Graining A_c = P^T A_f P!
    /// Computed directly from the local 3x3 support of each coarse basis function (O(L^2) exact,
    /// zero approximation, preserves exact symmetry and SPD coercivity across all RG scales!).
    fn galerkin_coarsen(&self) -> Self {
        let lf = self.l;
        let lc = lf / 2;
        let mut wc = vec![[0.0_f64; 9]; lc * lc];
        let p_w = |d: isize| -> f64 {
            match d {
                0 => 1.0,
                -1 | 1 => 0.5,
                _ => 0.0,
            }
        };
        for ic in 0..lc {
            for jc in 0..lc {
                // Coarse test basis e_{(ic, jc)} has fine support (2*ic + a, 2*jc + b) for a,b in {-1,0,1}
                // Its image under A_f has support (2*ic + a + di, 2*jc + b + dj), which can overlap
                // coarse trial basis (ic + dic, jc + djc) for dic, djc in {-1, 0, 1}.
                let mut stc = [0.0_f64; 9];
                for a in -1isize..=1 {
                    let wa = p_w(a);
                    let fi = Self::wrap(2 * (ic as isize) + a, lf);
                    for b in -1isize..=1 {
                        let wab = wa * p_w(b);
                        let fj = Self::wrap(2 * (jc as isize) + b, lf);
                        let stf = &self.w[fi * lf + fj];
                        for di in -1isize..=1 {
                            for dj in -1isize..=1 {
                                let a_val = stf[((di + 1) * 3 + (dj + 1)) as usize];
                                if a_val == 0.0 {
                                    continue;
                                }
                                // Relative fine offset from (2*ic, 2*jc) is (a + di, b + dj) in [-2, 2]^2.
                                let oi = a + di;
                                let oj = b + dj;
                                // Which coarse offsets (dic, djc) in {-1, 0, 1}^2 have P weight at (oi, oj)?
                                for dic in -1isize..=1 {
                                    let qi = oi - 2 * dic;
                                    if qi < -1 || qi > 1 {
                                        continue;
                                    }
                                    let wqi = p_w(qi);
                                    for djc in -1isize..=1 {
                                        let qj = oj - 2 * djc;
                                        if qj < -1 || qj > 1 {
                                            continue;
                                        }
                                        let contrib = wab * a_val * wqi * p_w(qj);
                                        stc[((dic + 1) * 3 + (djc + 1)) as usize] += contrib;
                                    }
                                }
                            }
                        }
                    }
                }
                wc[ic * lc + jc] = stc;
            }
        }
        Self { l: lc, w: wc }
    }
}

struct RgMultigridHierarchy {
    levels: Vec<Stencil9Grid>, // levels[0] = L, ..., levels[last] = 2
}

impl RgMultigridHierarchy {
    fn build(fine: Stencil9Grid) -> Self {
        let mut levels = vec![fine];
        while levels.last().unwrap().l > 2 {
            let next = levels.last().unwrap().galerkin_coarsen();
            levels.push(next);
        }
        Self { levels }
    }

    /// Exact dense 4x4 Gaussian elimination on the coarsest 2x2 torus level!
    fn solve_coarsest_2x2(grid: &Stencil9Grid, rhs: &[f64], u: &mut [f64]) {
        assert_eq!(grid.l, 2);
        let mut mat = [[0.0_f64; 4]; 4];
        let mut e = [0.0_f64; 4];
        let mut col = [0.0_f64; 4];
        for j in 0..4 {
            e[j] = 1.0;
            grid.apply(&e, &mut col);
            for i in 0..4 {
                mat[i][j] = col[i];
            }
            e[j] = 0.0;
        }
        let mut b = [rhs[0], rhs[1], rhs[2], rhs[3]];
        for c in 0..4 {
            let mut piv = c;
            for r in (c + 1)..4 {
                if mat[r][c].abs() > mat[piv][c].abs() {
                    piv = r;
                }
            }
            if piv != c {
                mat.swap(c, piv);
                b.swap(c, piv);
            }
            let d = mat[c][c];
            for r in (c + 1)..4 {
                let f = mat[r][c] / d;
                for k in c..4 {
                    mat[r][k] -= f * mat[c][k];
                }
                b[r] -= f * b[c];
            }
        }
        for i in (0..4).rev() {
            let mut s = b[i];
            for k in (i + 1)..4 {
                s -= mat[i][k] * u[k];
            }
            u[i] = s / mat[i][i];
        }
    }

    /// Symmetric V-cycle preconditioner M^{-1} rhs (exact SPD preconditioner for PCG!).
    fn v_cycle(&self, lvl: usize, rhs: &[f64], u: &mut [f64], nu: usize) {
        let grid = &self.levels[lvl];
        if lvl + 1 == self.levels.len() {
            Self::solve_coarsest_2x2(grid, rhs, u);
            return;
        }
        let n = grid.l * grid.l;
        // Pre-smoothing (forward)
        for _ in 0..nu {
            grid.gs_sweep(u, rhs, false);
        }
        // Residual r = rhs - A u
        let mut au = vec![0.0_f64; n];
        grid.apply(u, &mut au);
        let mut res = vec![0.0_f64; n];
        for i in 0..n {
            res[i] = rhs[i] - au[i];
        }
        // Restrict r_c = P^T r
        let lc = grid.l / 2;
        let mut rc = vec![0.0_f64; lc * lc];
        Stencil9Grid::restrict_adjoint(&res, &mut rc, lc);
        // Coarse solve
        let mut ec = vec![0.0_f64; lc * lc];
        self.v_cycle(lvl + 1, &rc, &mut ec, nu);
        // Prolong u += P e_c
        Stencil9Grid::prolong_add(&ec, u, lc);
        // Post-smoothing (reverse for exact symmetry!)
        for _ in 0..nu {
            grid.gs_sweep(u, rhs, true);
        }
    }
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    let mut s = 0.0;
    for i in 0..a.len() {
        s += a[i] * b[i];
    }
    s
}

fn norm2(a: &[f64]) -> f64 {
    dot(a, a).sqrt()
}

/// Damped Jacobi baseline (omega = 0.8) exposing z = 2 critical slowing down.
fn solve_damped_jacobi(grid: &Stencil9Grid, rhs: &[f64], tol: f64, max_iters: usize) -> (usize, f64, f64) {
    let t0 = Instant::now();
    let n = grid.l * grid.l;
    let mut u = vec![0.0_f64; n];
    let mut au = vec![0.0_f64; n];
    let bnorm = norm2(rhs).max(1e-30);
    let omega = 0.8_f64;
    let mut rel = 1.0;
    let mut it = 0usize;
    while it < max_iters {
        grid.apply(&u, &mut au);
        let mut r2 = 0.0;
        for i in 0..n {
            let r = rhs[i] - au[i];
            r2 += r * r;
            u[i] += omega * r / grid.w[i][4];
        }
        rel = r2.sqrt() / bnorm;
        it += 1;
        if rel < tol {
            break;
        }
    }
    (it, rel, t0.elapsed().as_secs_f64() * 1e3)
}

/// Plain Conjugate Gradient baseline exposing O(L) / O(1/m) critical slowing down.
fn solve_plain_cg(grid: &Stencil9Grid, rhs: &[f64], tol: f64, max_iters: usize) -> (usize, f64, f64) {
    let t0 = Instant::now();
    let n = grid.l * grid.l;
    let mut u = vec![0.0_f64; n];
    let mut r = rhs.to_vec();
    let mut p = r.clone();
    let mut ap = vec![0.0_f64; n];
    let bnorm = norm2(rhs).max(1e-30);
    let mut rr = dot(&r, &r);
    let mut rel = rr.sqrt() / bnorm;
    let mut it = 0usize;
    while it < max_iters && rel >= tol {
        grid.apply(&p, &mut ap);
        let pap = dot(&p, &ap);
        if pap <= 1e-30 {
            break;
        }
        let alpha = rr / pap;
        for i in 0..n {
            u[i] += alpha * p[i];
            r[i] -= alpha * ap[i];
        }
        let rr_new = dot(&r, &r);
        rel = rr_new.sqrt() / bnorm;
        let beta = rr_new / rr.max(1e-30);
        for i in 0..n {
            p[i] = r[i] + beta * p[i];
        }
        rr = rr_new;
        it += 1;
    }
    (it, rel, t0.elapsed().as_secs_f64() * 1e3)
}

/// Kadanoff-Wilson Block-Spin RG Galerkin Multigrid-Preconditioned CG (`RG-MG-PCG`).
fn solve_rg_mg_pcg(hier: &RgMultigridHierarchy, rhs: &[f64], tol: f64, max_iters: usize) -> (usize, f64, f64) {
    let t0 = Instant::now();
    let grid = &hier.levels[0];
    let n = grid.l * grid.l;
    let mut u = vec![0.0_f64; n];
    let mut r = rhs.to_vec();
    let mut z = vec![0.0_f64; n];
    hier.v_cycle(0, &r, &mut z, 2);
    let mut p = z.clone();
    let mut ap = vec![0.0_f64; n];
    let bnorm = norm2(rhs).max(1e-30);
    let mut rz = dot(&r, &z);
    let mut rel = norm2(&r) / bnorm;
    let mut it = 0usize;
    while it < max_iters && rel >= tol {
        grid.apply(&p, &mut ap);
        let pap = dot(&p, &ap);
        if pap <= 1e-30 {
            break;
        }
        let alpha = rz / pap;
        for i in 0..n {
            u[i] += alpha * p[i];
            r[i] -= alpha * ap[i];
        }
        rel = norm2(&r) / bnorm;
        it += 1;
        if rel < tol {
            break;
        }
        for v in &mut z {
            *v = 0.0;
        }
        hier.v_cycle(0, &r, &mut z, 2);
        let rz_new = dot(&r, &z);
        let beta = rz_new / rz.max(1e-30);
        for i in 0..n {
            p[i] = z[i] + beta * p[i];
        }
        rz = rz_new;
    }
    (it, rel, t0.elapsed().as_secs_f64() * 1e3)
}

/// Multi-scale RHS exciting BOTH critical infrared zero/low-k modes and UV modes.
fn make_multiscale_rhs(l: usize) -> Vec<f64> {
    let mut rhs = vec![0.0_f64; l * l];
    for i in 0..l {
        let x = 2.0 * std::f64::consts::PI * (i as f64) / (l as f64);
        for j in 0..l {
            let y = 2.0 * std::f64::consts::PI * (j as f64) / (l as f64);
            rhs[i * l + j] = 0.35 + x.sin() * y.cos() + 0.4 * (3.0 * x + 2.0 * y).sin()
                + 0.25 * if (i + j) % 2 == 0 { 1.0 } else { -1.0 };
        }
    }
    rhs
}

/// Verify exact Galerkin energy identity: u_c^T (P^T A_f P) u_c == (P u_c)^T A_f (P u_c).
fn check_galerkin_energy_identity(fine: &Stencil9Grid, coarse: &Stencil9Grid) -> f64 {
    let lc = coarse.l;
    let lf = fine.l;
    let mut uc = vec![0.0_f64; lc * lc];
    for i in 0..(lc * lc) {
        uc[i] = ((i as f64) * 0.713).sin() + 0.3 * ((i as f64) * 1.17).cos();
    }
    let mut auc = vec![0.0_f64; lc * lc];
    coarse.apply(&uc, &mut auc);
    let e_coarse = dot(&uc, &auc);

    let mut pf = vec![0.0_f64; lf * lf];
    Stencil9Grid::prolong_add(&uc, &mut pf, lc);
    let mut apf = vec![0.0_f64; lf * lf];
    fine.apply(&pf, &mut apf);
    let e_fine = dot(&pf, &apf);

    (e_coarse - e_fine).abs() / e_fine.abs().max(1e-30)
}

/// Wilson-Fisher RG flow dg/dl = eps * g - c * g^2 (RK4 vs exact analytical solution).
fn wilson_fisher_flow(g0: f64, eps: f64, c: f64, ell_max: f64, steps: usize) -> (f64, f64, f64) {
    let dl = ell_max / (steps as f64);
    let rhs = |g: f64| eps * g - c * g * g;
    let mut g = g0;
    for _ in 0..steps {
        let k1 = rhs(g);
        let k2 = rhs(g + 0.5 * dl * k1);
        let k3 = rhs(g + 0.5 * dl * k2);
        let k4 = rhs(g + dl * k3);
        g += (dl / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4);
    }
    let g_star = eps / c;
    let g_exact = g_star / (1.0 + (g_star / g0 - 1.0) * (-eps * ell_max).exp());
    (g, g_exact, (g - g_exact).abs())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 5 && args[1] == "--query" {
        // 4D blind oracle query: [log10_mass_sq, grid_L_pow, coupling_lambda, solver_mode]
        let log_m2: f64 = args[2].parse().unwrap_or(-4.0);
        let l_pow: u32 = args[3].parse::<f64>().unwrap_or(5.0).round().max(3.0).min(6.0) as u32;
        let lam: f64 = args[4].parse::<f64>().unwrap_or(0.5).max(0.0).min(4.0);
        let m2 = 10.0_f64.powf(log_m2.max(-7.0).min(2.0));
        let l = 1usize << l_pow;
        let grid = Stencil9Grid::new_phi4_lattice(l, m2, lam);
        let hier = RgMultigridHierarchy::build(grid.clone());
        let rhs = make_multiscale_rhs(l);
        let (it_cg, res_cg, ms_cg) = solve_plain_cg(&grid, &rhs, 1e-12, 5000);
        let (it_mg, res_mg, ms_mg) = solve_rg_mg_pcg(&hier, &rhs, 1e-12, 200);
        let ratio = (it_cg as f64) / (it_mg.max(1) as f64);
        println!(
            "{{\"l\":{},\"m2\":{:.6e},\"it_cg\":{},\"it_mg\":{},\"res_cg\":{:.3e},\"res_mg\":{:.3e},\"ms_cg\":{:.4},\"ms_mg\":{:.4},\"iter_speedup\":{:.4}}}",
            l, m2, it_cg, it_mg, res_cg, res_mg, ms_cg, ms_mg, ratio
        );
        return;
    }

    println!("=== STAGE 1 (ROUND 2): CRITICAL SLOWING-DOWN & KADANOFF-WILSON RG MULTIGRID ORACLE ===");
    println!("\n--- 1. Critical Slowing-Down Sweep at m^2 = 1e-6 (phi^4 lambda = 0.0 homogeneous & 0.5 heterogeneous) ---");
    for &lam in &[0.0_f64, 0.5_f64] {
        println!("  [phi^4 coupling lambda = {:.1}]", lam);
        for &l in &[16usize, 32, 64] {
            let grid = Stencil9Grid::new_phi4_lattice(l, 1e-6, lam);
            let hier = RgMultigridHierarchy::build(grid.clone());
            let gal_err = check_galerkin_energy_identity(&hier.levels[0], &hier.levels[1]);
            let rhs = make_multiscale_rhs(l);
            let (it_jac, res_jac, ms_jac) = solve_damped_jacobi(&grid, &rhs, 1e-12, 2000);
            let (it_cg, res_cg, ms_cg) = solve_plain_cg(&grid, &rhs, 1e-12, 4000);
            let (it_mg, res_mg, ms_mg) = solve_rg_mg_pcg(&hier, &rhs, 1e-12, 200);
            println!(
                "    L={:2} | Jac: it={:4} res={:.2e} ({:6.2}ms) | CG: it={:4} res={:.2e} ({:6.2}ms) | RG-MG-PCG: it={:2} res={:.2e} ({:5.2}ms) | speedup={:5.1}x iters, {:5.2}x wall | gal_err={:.2e}",
                l, it_jac, res_jac, ms_jac, it_cg, res_cg, ms_cg, it_mg, res_mg, ms_mg,
                (it_cg as f64) / (it_mg as f64), ms_cg / ms_mg.max(1e-6), gal_err
            );
        }
    }

    println!("\n--- 2. Honest Heavily-Gapped Control (L = 64, m^2 = 10.0, lambda = 0.5) ---");
    let grid_gap = Stencil9Grid::new_phi4_lattice(64, 10.0, 0.5);
    let hier_gap = RgMultigridHierarchy::build(grid_gap.clone());
    let rhs_gap = make_multiscale_rhs(64);
    let (it_cg_g, res_cg_g, ms_cg_g) = solve_plain_cg(&grid_gap, &rhs_gap, 1e-12, 4000);
    let (it_mg_g, res_mg_g, ms_mg_g) = solve_rg_mg_pcg(&hier_gap, &rhs_gap, 1e-12, 200);
    println!(
        "  Gapped m^2=10.0 | CG: it={:2} res={:.2e} ({:.2}ms) | RG-MG-PCG: it={:2} res={:.2e} ({:.2}ms)",
        it_cg_g, res_cg_g, ms_cg_g, it_mg_g, res_mg_g, ms_mg_g
    );

    println!("\n--- 3. Wilson-Fisher RG Beta-Function Flow (eps = 1.0, c = 1.5 -> g* = 0.666667) ---");
    for &g0 in &[0.05_f64, 0.20, 0.6666666666666666, 2.0, 5.0] {
        let (g_num, g_ex, err) = wilson_fisher_flow(g0, 1.0, 1.5, 10.0, 2000);
        println!("  g0={:6.3} -> g(10)={:.10} (exact={:.10}, rk4_err={:.2e}, dist_g*={:.2e})",
            g0, g_num, g_ex, err, (g_num - 1.0/1.5).abs());
    }

    println!("\n--- 4. Exact 1D Ising Decimation (t' = t^2) vs 2D Migdal-Kadanoff (t' = 4t^2/(1+t^2)^2) ---");
    let mut t1 = 0.9_f64;
    for step in 0..5 {
        println!("  1D Ising step {}: t = {:.8}", step, t1);
        t1 = t1 * t1;
    }
    let tc_mk = 0.2955977425220848_f64; // root of t^3 + t^2 + 3t - 1 = 0
    for &(label, t0) in &[("Subcritical", tc_mk - 0.01), ("Critical", tc_mk), ("Ordered", tc_mk + 0.01)] {
        let mut t = t0;
        for _ in 0..10 {
            let d = 1.0 + t * t;
            t = 4.0 * t * t / (d * d);
        }
        println!("  2D MK-RG {:11} (t0={:.6}) -> t(10) = {:.6}", label, t0, t);
    }
}
