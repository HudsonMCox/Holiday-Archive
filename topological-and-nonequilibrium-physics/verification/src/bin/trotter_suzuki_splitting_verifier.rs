// Pure-Rust exact numerical oracle for Lie-Trotter (1st-order) vs Strang-Suzuki (2nd-order)
// Product Formula Splitting for Non-Commuting SU(2) Generators H = X + Z,
// Exact Unitarity, O(dt) vs O(dt^2) Convergence, and Non-Commutativity Wall.
// Zero external crates, compiled with rustc -O.

#[derive(Clone, Copy)]
struct C { r: f64, i: f64 }
impl C {
    fn new(r: f64, i: f64) -> Self { C { r, i } }
    fn add(self, o: C) -> C { C::new(self.r + o.r, self.i + o.i) }
    fn sub(self, o: C) -> C { C::new(self.r - o.r, self.i - o.i) }
    fn mul(self, o: C) -> C { C::new(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r) }
    fn conj(self) -> C { C::new(self.r, -self.i) }
    fn norm2(self) -> f64 { self.r * self.r + self.i * self.i }
}

type M2 = [[C; 2]; 2];

fn mmul(a: M2, b: M2) -> M2 {
    let z = C::new(0.0, 0.0);
    let mut out = [[z; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            out[i][j] = a[i][0].mul(b[0][j]).add(a[i][1].mul(b[1][j]));
        }
    }
    out
}

fn mpow(mut base: M2, mut n: usize) -> M2 {
    let mut acc = [[C::new(1.0, 0.0), C::new(0.0, 0.0)], [C::new(0.0, 0.0), C::new(1.0, 0.0)]];
    while n > 0 {
        if n & 1 == 1 { acc = mmul(acc, base); }
        base = mmul(base, base);
        n >>= 1;
    }
    acc
}

fn frob_diff(a: M2, b: M2) -> f64 {
    let mut s = 0.0;
    for i in 0..2 {
        for j in 0..2 { s += a[i][j].sub(b[i][j]).norm2(); }
    }
    s.sqrt()
}

fn unitarity_err(u: M2) -> f64 {
    let ud = [[u[0][0].conj(), u[1][0].conj()], [u[0][1].conj(), u[1][1].conj()]];
    let p = mmul(ud, u);
    let id = [[C::new(1.0, 0.0), C::new(0.0, 0.0)], [C::new(0.0, 0.0), C::new(1.0, 0.0)]];
    frob_diff(p, id)
}

// exp(-i * t * X) = cos(t) I - i sin(t) X
fn exp_x(t: f64) -> M2 {
    let (c, s) = (t.cos(), t.sin());
    [[C::new(c, 0.0), C::new(0.0, -s)], [C::new(0.0, -s), C::new(c, 0.0)]]
}

// exp(-i * t * Z) = diag(e^{-it}, e^{+it})
fn exp_z(t: f64) -> M2 {
    let (c, s) = (t.cos(), t.sin());
    [[C::new(c, -s), C::new(0.0, 0.0)], [C::new(0.0, 0.0), C::new(c, s)]]
}

// Exact exp(-i * t * (X + Z)): since (X + Z)^2 = 2 I, exp(-i t (X+Z)) = cos(sqrt(2) t) I - i sin(sqrt(2) t) (X+Z)/sqrt(2)
fn exp_exact_xz(t: f64) -> M2 {
    let s2 = (2.0_f64).sqrt();
    let c = (s2 * t).cos();
    let s = (s2 * t).sin() / s2;
    [[C::new(c, -s), C::new(0.0, -s)], [C::new(0.0, -s), C::new(c, s)]]
}

fn main() {
    let t = 1.0_f64;
    let exact = exp_exact_xz(t);

    // 1. Lie-Trotter 1st-order vs Strang-Suzuki 2nd-order across N = 8, 16, 64 steps
    let trotter = |n: usize| -> f64 {
        let dt = t / (n as f64);
        let step = mmul(exp_x(dt), exp_z(dt));
        frob_diff(mpow(step, n), exact)
    };
    let strang = |n: usize| -> f64 {
        let dt = t / (n as f64);
        let step = mmul(mmul(exp_x(0.5 * dt), exp_z(dt)), exp_x(0.5 * dt));
        frob_diff(mpow(step, n), exact)
    };

    let t8 = trotter(8);
    let t16 = trotter(16);
    let t64 = trotter(64);
    let s8 = strang(8);
    let s16 = strang(16);
    let s64 = strang(64);

    let t_ratio = t8 / t16; // ~ 2.0 (1st order O(dt))
    let s_ratio = s8 / s16; // ~ 4.0 (2nd order O(dt^2))
    let strang_gain_64 = t64 / s64;

    // 2. Exact SU(2) Unitarity Preservation of Strang-Suzuki & Commuting Zero-Error Control
    let dt64 = t / 64.0;
    let u_strang64 = mpow(mmul(mmul(exp_x(0.5 * dt64), exp_z(dt64)), exp_x(0.5 * dt64)), 64);
    let u_err = unitarity_err(u_strang64);
    // Commuting control: exp(-i t (Z + Z)) === exp(-i t Z) * exp(-i t Z) EXACT!
    let comm_err = frob_diff(mmul(exp_z(t), exp_z(t)), exp_z(2.0 * t));

    // 3. HONEST FAILURE WALL: Naive N = 1 splitting at t = 1.0 ignores [X, Z] = -2iY != 0!
    //    Single-step Lie-Trotter error explodes to > 0.75 (catastrophic non-commutativity wall!)
    let wall_n1_err = trotter(1);

    println!("=== LIE-TROTTER VS STRANG-SUZUKI SPLITTING & NON-COMMUTATIVITY WALL ORACLE ===");
    println!("Lie-Trotter (1st order): err(N=8)={:.6}, N=16={:.6}, N=64={:.6}, halving_ratio={:.4} (~2.0)",
             t8, t16, t64, t_ratio);
    println!("Strang-Suzuki (2nd order): err(N=8)={:.6}, N=16={:.6}, N=64={:.8}, halving_ratio={:.4} (~4.0), gain@64={:.2}x",
             s8, s16, s64, s_ratio, strang_gain_64);
    println!("SU(2) unitarity_err={:.3e}, commuting [Z,Z]=0 split_err={:.3e}", u_err, comm_err);
    println!("wall_noncommuting(N=1, t=1): Lie-Trotter err={:.6} (>0.75 vs 0.000 commuting!)", wall_n1_err);

    assert!((t_ratio - 2.0).abs() < 0.05);
    assert!((s_ratio - 4.0).abs() < 0.05);
    assert!(strang_gain_64 > 160.0);
    assert!(u_err < 1.0e-13);
    assert!(comm_err < 1.0e-15);
    assert!(wall_n1_err > 0.75);
    println!("ALL TROTTER-SUZUKI SPLITTING & NON-COMMUTATIVITY WALL CHECKS PASSED");
}
