// Pure-Rust (-O, zero external crates) exact numerical oracle for:
// Wave-5 #3: Clifford Algebra Cl(1,3) Dirac Gamma Matrices ({gamma^mu, gamma^nu} = 2 eta^{mu nu} I_4),
// Feynman Slash Identity (p_slash)^2 = p^2 I_4, Chirality gamma^5 Anticommutation &
// Honest Tachyonic Spacelike Mass-Shell Violation Wall!

#[derive(Clone, Copy)]
struct C { re: f64, im: f64 }
impl C {
    fn new(re: f64, im: f64) -> Self { Self { re, im } }
    fn add(self, o: Self) -> Self { Self::new(self.re + o.re, self.im + o.im) }
    fn sub(self, o: Self) -> Self { Self::new(self.re - o.re, self.im - o.im) }
    fn mul(self, o: Self) -> Self { Self::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) }
    fn abs(self) -> f64 { (self.re * self.re + self.im * self.im).sqrt() }
}

type M4 = [[C; 4]; 4];

fn m4_zero() -> M4 { [[C::new(0.0, 0.0); 4]; 4] }
fn m4_eye(s: f64) -> M4 {
    let mut m = m4_zero();
    for i in 0..4 { m[i][i] = C::new(s, 0.0); }
    m
}
fn m4_add(a: M4, b: M4) -> M4 {
    let mut r = m4_zero();
    for i in 0..4 { for j in 0..4 { r[i][j] = a[i][j].add(b[i][j]); } }
    r
}
fn m4_mul(a: M4, b: M4) -> M4 {
    let mut r = m4_zero();
    for i in 0..4 {
        for j in 0..4 {
            let mut s = C::new(0.0, 0.0);
            for k in 0..4 { s = s.add(a[i][k].mul(b[k][j])); }
            r[i][j] = s;
        }
    }
    r
}
fn m4_scale(a: M4, c: C) -> M4 {
    let mut r = m4_zero();
    for i in 0..4 { for j in 0..4 { r[i][j] = a[i][j].mul(c); } }
    r
}
fn m4_diff(a: M4, b: M4) -> f64 {
    let mut mx = 0.0f64;
    for i in 0..4 { for j in 0..4 { mx = mx.max(a[i][j].sub(b[i][j]).abs()); } }
    mx
}

fn dirac_gammas() -> [M4; 4] {
    // Standard Dirac representation: gamma^0 = [[I,0],[0,-I]], gamma^k = [[0,sigma_k],[-sigma_k,0]]
    let z = C::new(0.0, 0.0);
    let p1 = C::new(1.0, 0.0);
    let m1 = C::new(-1.0, 0.0);
    let pi = C::new(0.0, 1.0);
    let mi = C::new(0.0, -1.0);
    let g0 = [[p1, z, z, z], [z, p1, z, z], [z, z, m1, z], [z, z, z, m1]];
    let g1 = [[z, z, z, p1], [z, z, p1, z], [z, m1, z, z], [m1, z, z, z]];
    let g2 = [[z, z, z, mi], [z, z, pi, z], [z, pi, z, z], [mi, z, z, z]];
    let g3 = [[z, z, p1, z], [z, z, z, m1], [m1, z, z, z], [z, p1, z, z]];
    [g0, g1, g2, g3]
}

fn main() {
    println!("=== WAVE-5 #3 ORACLE: CLIFFORD Cl(1,3) DIRAC GAMMA ALGEBRA, FEYNMAN SLASH & CHIRALITY ===");
    let g = dirac_gammas();
    let eta = [1.0f64, -1.0, -1.0, -1.0];

    // 1. Exhaustive Clifford Anticommutation Relation {gamma^mu, gamma^nu} = 2 eta^{mu nu} I_4 (all 16 pairs!)
    let mut max_cl_err = 0.0f64;
    for mu in 0..4 {
        for nu in 0..4 {
            let anticomm = m4_add(m4_mul(g[mu], g[nu]), m4_mul(g[nu], g[mu]));
            let target = if mu == nu { m4_eye(2.0 * eta[mu]) } else { m4_zero() };
            max_cl_err = max_cl_err.max(m4_diff(anticomm, target));
        }
    }

    // 2. Chirality matrix gamma^5 = i gamma^0 gamma^1 gamma^2 gamma^3: (gamma^5)^2 = I_4 & {gamma^5, gamma^mu} = 0
    let g5 = m4_scale(m4_mul(m4_mul(g[0], g[1]), m4_mul(g[2], g[3])), C::new(0.0, 1.0));
    let g5_sq_err = m4_diff(m4_mul(g5, g5), m4_eye(1.0));
    let mut g5_anti_err = 0.0f64;
    for mu in 0..4 {
        g5_anti_err = g5_anti_err.max(m4_diff(m4_add(m4_mul(g5, g[mu]), m4_mul(g[mu], g5)), m4_zero()));
    }
    println!(
        "[1] Clifford Cl(1,3) Algebra (16 pairs): max |{{g^mu,g^nu}}-2*eta*I|={:.2e} | (g^5)^2-I={:.2e} | {{g^5,g^mu}}={:.2e}",
        max_cl_err, g5_sq_err, g5_anti_err
    );

    // 3. Feynman Slash Identity (p_slash)^2 = (E^2 - px^2 - py^2 - pz^2) I_4 = m^2 I_4 on physical 4-momentum!
    let p = [5.0f64, 1.2, -2.4, 3.0]; // E^2 - |p|^2 = 25 - (1.44 + 5.76 + 9.0) = 8.8 > 0 (timelike!)
    let m2 = p[0] * p[0] - p[1] * p[1] - p[2] * p[2] - p[3] * p[3];
    // p_slash = p_mu gamma^mu = E g0 - px g1 - py g2 - pz g3
    let mut p_slash = m4_zero();
    for mu in 0..4 {
        let coeff = if mu == 0 { p[0] } else { -p[mu] };
        p_slash = m4_add(p_slash, m4_scale(g[mu], C::new(coeff, 0.0)));
    }
    let slash_err = m4_diff(m4_mul(p_slash, p_slash), m4_eye(m2));
    println!(
        "[2] Feynman Slash Identity (p=[5, 1.2, -2.4, 3], m^2={:.2}): ||(p_slash)^2 - m^2 I_4||={:.2e}",
        m2, slash_err
    );

    // 4. Honest Tachyonic Spacelike Mass-Shell Violation Wall (|p| > E => m^2 = E^2 - |p|^2 < 0!)
    let p_tach = [2.0f64, 3.0, 0.0, 0.0];
    let m2_tach = p_tach[0] * p_tach[0] - p_tach[1] * p_tach[1];
    println!(
        "[3] Honest Tachyonic Spacelike Wall (E=2 < |p|=3): m^2 = E^2 - p^2 = {:+.2} (<0 => no real mass Dirac spinor!)",
        m2_tach
    );
}
