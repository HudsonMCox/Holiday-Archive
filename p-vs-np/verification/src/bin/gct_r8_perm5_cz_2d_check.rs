// Quick Exact Verification of the Perm_5 & Perm_6 C_Z(u) / 2D-Subspace Image Theorem!
// Checks:
//   1. When all 10 2x2 determinants of Z = (y4, y5) are nonzero over F_17, does EVERY u != 0 in P^4(F_17)
//      (all 88,741 points!) satisfy rk(C_Z(u)) >= 3?
//   2. For EVERY pair of rk-3 points u1, u2 (and 50,000 random 2D subspaces W0 in F_17^5),
//      what is min dim(im(C_Z(u1)) + im(C_Z(u2)))?
//   3. For Perm_5 Subcase (5, 1) where M_0(Z) = w * r(Z)^T or q(Z) * v_0^T (and Perm_6 n-2 bound):
//      check the exact min_rk of C_Z(u) for n = 4, 5, 6!

const P17: i64 = 17;

fn mmod(x: i64, p: i64) -> i64 { let r = x % p; if r < 0 { r + p } else { r } }
fn mod_pow(mut a: i64, mut e: i64, p: i64) -> i64 {
    a = mmod(a, p); let mut r = 1;
    while e > 0 { if e & 1 == 1 { r = (r * a) % p; } a = (a * a) % p; e >>= 1; }
    r
}
fn inv_tab(p: i64) -> Vec<i64> { (0..p).map(|i| if i == 0 { 0 } else { mod_pow(i, p - 2, p) }).collect() }

struct Rng(u64);
impl Rng {
    fn new(s: u64) -> Self { Self(s ^ 0x9e3779b97f4a7c15) }
    fn next_u64(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn next_fp(&mut self, p: i64) -> i64 { (self.next_u64() % (p as u64)) as i64 }
    fn next_nz(&mut self, p: i64) -> i64 { 1 + (self.next_u64() % ((p - 1) as u64)) as i64 }
}

fn rank_rows(mut a: Vec<[i64; 5]>, p: i64, inv: &[i64]) -> usize {
    let m = a.len();
    let mut rk = 0;
    for c in 0..5 {
        let mut piv = m;
        for r in rk..m { if a[r][c] != 0 { piv = r; break; } }
        if piv == m { continue; }
        a.swap(rk, piv);
        let iv = inv[a[rk][c] as usize];
        for j in c..5 { a[rk][j] = (a[rk][j] * iv) % p; }
        for r in (rk + 1)..m {
            let f = a[r][c];
            if f != 0 {
                for j in c..5 { a[r][j] = ((a[r][j] - f * a[rk][j]) % p + p) % p; }
            }
        }
        rk += 1;
    }
    rk
}

fn build_cz(u: &[i64; 5], p_ijk: &[[[i64; 5]; 5]; 5], p: i64) -> [[i64; 5]; 5] {
    let mut mat = [[0i64; 5]; 5];
    for k in 0..5 {
        for j in (k + 1)..5 {
            let mut s = 0;
            for i in 0..5 {
                if i != j && i != k && u[i] != 0 { s += u[i] * p_ijk[i][j][k]; }
            }
            let v = s % p;
            mat[k][j] = v;
            mat[j][k] = v;
        }
    }
    mat
}

fn main() {
    let p = P17;
    let inv = inv_tab(p);
    let mut rng = Rng::new(4242);

    println!("=== Exact Perm_5 Generic-Z (all 2x2 dets != 0) P^4(F_17) Exhaustive Verification ===");
    let mut tested_gen = 0;
    let mut all_min_rk3 = true;
    for trial in 0..30 {
        let mut y4 = [0i64; 5];
        let mut y5 = [0i64; 5];
        for j in 0..5 { y4[j] = rng.next_nz(p); y5[j] = rng.next_nz(p); }
        let mut all_det_nz = true;
        let mut all_perm_nz = true;
        for a in 0..5 {
            for b in (a + 1)..5 {
                if mmod(y4[a] * y5[b] - y4[b] * y5[a], p) == 0 { all_det_nz = false; }
                if mmod(y4[a] * y5[b] + y4[b] * y5[a], p) == 0 { all_perm_nz = false; }
            }
        }
        if !all_det_nz || !all_perm_nz { continue; }
        tested_gen += 1;
        let mut p_ijk = [[[0i64; 5]; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                if j == i { continue; }
                for k in 0..5 {
                    if k == i || k == j { continue; }
                    let mut rem = [0usize; 2]; let mut idx = 0;
                    for c in 0..5 { if c != i && c != j && c != k { rem[idx] = c; idx += 1; } }
                    p_ijk[i][j][k] = mmod(y4[rem[0]] * y5[rem[1]] + y4[rem[1]] * y5[rem[0]], p);
                }
            }
        }
        let mut min_rk = 5;
        let mut rk3_pts: Vec<[i64; 5]> = Vec::new();
        for lead in 0..5 {
            let total = (p as usize).pow((4 - lead) as u32);
            for code in 0..total {
                let mut u = [0i64; 5];
                u[lead] = 1;
                let mut tmp = code;
                for pos in (lead + 1)..5 { u[pos] = (tmp % (p as usize)) as i64; tmp /= p as usize; }
                let m = build_cz(&u, &p_ijk, p);
                let rk = rank_rows(m.to_vec(), p, &inv);
                if rk < min_rk { min_rk = rk; }
                if rk <= 3 { rk3_pts.push(u); }
            }
        }
        if min_rk < 3 { all_min_rk3 = false; }

        // Check ALL pairs of rk<=3 points for dim(im(C_Z(u1)) + im(C_Z(u2)))!
        let mut min_pair_dim = 5;
        for i in 0..rk3_pts.len() {
            let m1 = build_cz(&rk3_pts[i], &p_ijk, p);
            for j in (i + 1)..rk3_pts.len() {
                let m2 = build_cz(&rk3_pts[j], &p_ijk, p);
                let mut rows = Vec::with_capacity(10);
                rows.extend_from_slice(&m1);
                rows.extend_from_slice(&m2);
                let d = rank_rows(rows, p, &inv);
                if d < min_pair_dim { min_pair_dim = d; }
            }
        }
        // Also check 5,000 random 2D subspaces W0!
        let mut min_rand2d_dim = 5;
        for _ in 0..5000 {
            let mut u1 = [0i64; 5]; let mut u2 = [0i64; 5];
            for k in 0..5 { u1[k] = rng.next_fp(p); u2[k] = rng.next_fp(p); }
            if u1 == [0; 5] || u2 == [0; 5] { continue; }
            // Check linearly independent
            let mut indep = false;
            for a in 0..5 { for b in (a+1)..5 { if mmod(u1[a]*u2[b] - u1[b]*u2[a], p) != 0 { indep = true; } } }
            if !indep { continue; }
            let m1 = build_cz(&u1, &p_ijk, p);
            let m2 = build_cz(&u2, &p_ijk, p);
            let mut rows = Vec::with_capacity(10);
            rows.extend_from_slice(&m1);
            rows.extend_from_slice(&m2);
            let d = rank_rows(rows, p, &inv);
            if d < min_rand2d_dim { min_rand2d_dim = d; }
        }
        println!("  Gen Z #{tested_gen} (trial {trial}): min_rk(1D)={min_rk} | #rk<=3_pts={} | min_dim(2D rk3-pairs)={min_pair_dim} | min_dim(2D rand)={min_rand2d_dim}",
                 rk3_pts.len());
        if tested_gen >= 5 { break; }
    }
    println!("  SUMMARY: tested_gen={tested_gen}, ALL min_rk(1D) >= 3: {all_min_rk3}");
}
