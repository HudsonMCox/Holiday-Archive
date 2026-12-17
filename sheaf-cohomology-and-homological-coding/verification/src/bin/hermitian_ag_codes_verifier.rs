// Round 4 Stage 1: Exact Blind Rust Oracle for Maximal Hermitian Algebraic-Geometric (Goppa)
// Codes on y^q + y = x^{q+1} over F_{q^2} (F_4, F_9, F_16), Breaking the Reed-Solomon Length Wall
// N <= |F|, plus Exact Riemann-Roch Erasure & Berlekamp-Welch Error-Locator Decoding.
// Strictly Zero Twistor Theory. Pure Rust std, compiled with `rustc -O`.

use std::time::Instant;

// ---------------------------------------------------------------------------
// Exact Finite Field F_16 = F_2[a] / (a^4 + a + 1) (4-bit nibbles 0..16)
// ---------------------------------------------------------------------------
#[derive(Clone)]
struct F16 {
    mul_tbl: [[u8; 16]; 16],
    inv_tbl: [u8; 16],
}

impl F16 {
    fn new() -> Self {
        let mut mul_tbl = [[0u8; 16]; 16];
        for a in 0..16u8 {
            for b in 0..16u8 {
                let mut p = 0u8;
                let mut aa = a;
                let mut bb = b;
                for _ in 0..4 {
                    if (bb & 1) != 0 {
                        p ^= aa;
                    }
                    let hi = aa & 0x08;
                    aa = (aa << 1) & 0x0F;
                    if hi != 0 {
                        aa ^= 0x03; // x^4 = x + 1 -> 0b0011
                    }
                    bb >>= 1;
                }
                mul_tbl[a as usize][b as usize] = p;
            }
        }
        let mut inv_tbl = [0u8; 16];
        for a in 1..16u8 {
            for b in 1..16u8 {
                if mul_tbl[a as usize][b as usize] == 1 {
                    inv_tbl[a as usize] = b;
                    break;
                }
            }
        }
        Self { mul_tbl, inv_tbl }
    }
    #[inline]
    fn add(&self, a: u8, b: u8) -> u8 { a ^ b }
    #[inline]
    fn mul(&self, a: u8, b: u8) -> u8 { self.mul_tbl[a as usize][b as usize] }
    #[inline]
    fn inv(&self, a: u8) -> u8 {
        assert!(a != 0, "F16 div by zero");
        self.inv_tbl[a as usize]
    }
    fn pow(&self, mut base: u8, mut exp: usize) -> u8 {
        let mut res = 1u8;
        while exp > 0 {
            if (exp & 1) == 1 {
                res = self.mul(res, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        res
    }
}

// ---------------------------------------------------------------------------
// Exact Finite Field F_4 = F_2[a] / (a^2 + a + 1) (2-bit crumbs 0..4)
// ---------------------------------------------------------------------------
fn f4_mul(a: u8, b: u8) -> u8 {
    let mut p = 0u8;
    let mut aa = a & 3;
    let mut bb = b & 3;
    for _ in 0..2 {
        if (bb & 1) != 0 { p ^= aa; }
        let hi = aa & 2;
        aa = (aa << 1) & 3;
        if hi != 0 { aa ^= 3; } // x^2 = x + 1
        bb >>= 1;
    }
    p
}
fn f4_pow(mut a: u8, mut e: usize) -> u8 {
    let mut r = 1u8;
    while e > 0 {
        if (e & 1) == 1 { r = f4_mul(r, a); }
        a = f4_mul(a, a);
        e >>= 1;
    }
    r
}

// ---------------------------------------------------------------------------
// Exact Finite Field F_9 = F_3[i] / (i^2 + 1) (elements 3*a + b, a,b in 0..3)
// ---------------------------------------------------------------------------
fn f9_add(x: u8, y: u8) -> u8 {
    let (a, b) = (x / 3, x % 3);
    let (c, d) = (y / 3, y % 3);
    ((a + c) % 3) * 3 + ((b + d) % 3)
}
fn f9_mul(x: u8, y: u8) -> u8 {
    let (a, b) = (x / 3, x % 3);
    let (c, d) = (y / 3, y % 3);
    // (a + bi)(c + di) = (ac - bd) + (ad + bc)i mod 3
    let re = (a * c + 3 * 3 - b * d) % 3;
    let im = (a * d + b * c) % 3;
    re * 3 + im
}
fn f9_pow(mut a: u8, mut e: usize) -> u8 {
    let mut r = 3u8; // 1 + 0*i = 3
    while e > 0 {
        if (e & 1) == 1 { r = f9_mul(r, a); }
        a = f9_mul(a, a);
        e >>= 1;
    }
    r
}

/// Enumerate affine rational points of H_4: y^4 + y = x^5 over F_16 (exact q^3 = 64 points!).
fn hermitian_f16_points(f16: &F16) -> Vec<(u8, u8)> {
    let mut pts = Vec::new();
    for x in 0..16u8 {
        let rhs = f16.pow(x, 5);
        for y in 0..16u8 {
            let lhs = f16.add(f16.pow(y, 4), y);
            if lhs == rhs {
                pts.push((x, y));
            }
        }
    }
    pts
}

/// Weierstrass pole-order basis L(m P_inf) = { x^i y^j : 4*i + 5*j <= m, 0 <= j <= 3 } on H_4.
fn hermitian_f16_basis(m: usize) -> Vec<(usize, usize)> {
    let mut basis = Vec::new();
    for j in 0..4usize {
        let mut i = 0usize;
        while 4 * i + 5 * j <= m {
            basis.push((i, j));
            i += 1;
        }
    }
    basis.sort_by_key(|&(i, j)| (4 * i + 5 * j, j));
    basis
}

fn eval_basis_f16(f16: &F16, pt: (u8, u8), ij: (usize, usize)) -> u8 {
    f16.mul(f16.pow(pt.0, ij.0), f16.pow(pt.1, ij.1))
}

/// Gauss-Jordan solver over F_16 for overdetermined/square system A * x = b (rows >= cols).
fn solve_f16(f16: &F16, mut mat: Vec<Vec<u8>>, cols: usize) -> Option<Vec<u8>> {
    let rows = mat.len();
    let mut r_piv = 0usize;
    for col in 0..cols {
        let mut piv = None;
        for rr in r_piv..rows {
            if mat[rr][col] != 0 {
                piv = Some(rr);
                break;
            }
        }
        let piv = piv?;
        mat.swap(r_piv, piv);
        let inv_p = f16.inv(mat[r_piv][col]);
        for c in col..=cols {
            mat[r_piv][c] = f16.mul(mat[r_piv][c], inv_p);
        }
        for rr in 0..rows {
            if rr != r_piv && mat[rr][col] != 0 {
                let fac = mat[rr][col];
                for c in col..=cols {
                    let prod = f16.mul(fac, mat[r_piv][c]);
                    mat[rr][c] = f16.add(mat[rr][c], prod);
                }
            }
        }
        r_piv += 1;
    }
    Some((0..cols).map(|i| mat[i][cols]).collect())
}

/// Find a non-zero vector in the right nullspace of an m x n matrix over F_16 (with free variable).
fn nullspace_vector_f16(f16: &F16, mut mat: Vec<Vec<u8>>, cols: usize) -> Option<Vec<u8>> {
    let rows = mat.len();
    let mut pivot_cols = Vec::new();
    let mut r_piv = 0usize;
    for col in 0..cols {
        let mut piv = None;
        for rr in r_piv..rows {
            if mat[rr][col] != 0 {
                piv = Some(rr);
                break;
            }
        }
        if let Some(p) = piv {
            mat.swap(r_piv, p);
            let inv_p = f16.inv(mat[r_piv][col]);
            for c in col..cols {
                mat[r_piv][c] = f16.mul(mat[r_piv][c], inv_p);
            }
            for rr in 0..rows {
                if rr != r_piv && mat[rr][col] != 0 {
                    let fac = mat[rr][col];
                    for c in col..cols {
                        let prod = f16.mul(fac, mat[r_piv][c]);
                        mat[rr][c] = f16.add(mat[rr][c], prod);
                    }
                }
            }
            pivot_cols.push(col);
            r_piv += 1;
        }
    }
    // Find first free column (preferring a free column inside the Lambda block if possible)
    let free_col = (0..cols).find(|c| !pivot_cols.contains(c))?;
    let mut vec = vec![0u8; cols];
    vec[free_col] = 1;
    for (row_idx, &pc) in pivot_cols.iter().enumerate() {
        vec[pc] = mat[row_idx][free_col]; // characteristic 2 -> -val == val!
    }
    Some(vec)
}

/// Exact Berlekamp-Welch / Riemann-Roch Error-Locator AG Decoder over H_4(F_16):
/// Corrects up to t <= floor((d - 1 - g) / 2) = 5 arbitrary symbol errors!
fn ag_berlekamp_welch_decode_f16(
    f16: &F16,
    pts: &[(u8, u8)],
    basis_m: &[(usize, usize)],
    m_pole: usize,
    t_max: usize,
    received: &[u8],
) -> Option<Vec<u8>> {
    let g = 6usize;
    let mu = t_max + g; // 11 for t_max = 5
    let basis_lam = hermitian_f16_basis(mu);
    let basis_q = hermitian_f16_basis(m_pole + mu);
    let n = pts.len();
    let n_lam = basis_lam.len();
    let n_q = basis_q.len();
    let total_cols = n_lam + n_q;

    // Homogeneous system: r_l * Lambda(P_l) + Q(P_l) = 0  (char 2 -> + == -)
    let mut mat = vec![vec![0u8; total_cols]; n];
    for (row_idx, &pt) in pts.iter().enumerate() {
        let rl = received[row_idx];
        for (c, &ij) in basis_lam.iter().enumerate() {
            mat[row_idx][c] = f16.mul(rl, eval_basis_f16(f16, pt, ij));
        }
        for (c, &ij) in basis_q.iter().enumerate() {
            mat[row_idx][n_lam + c] = eval_basis_f16(f16, pt, ij);
        }
    }
    let sol = nullspace_vector_f16(f16, mat, total_cols)?;
    let lam_coeffs = &sol[..n_lam];
    let q_coeffs = &sol[n_lam..];

    // Evaluate Lambda(P_l) and Q(P_l): wherever Lambda(P_l) != 0, f(P_l) = Q(P_l) / Lambda(P_l)!
    let k = basis_m.len();
    let mut eqs = Vec::new();
    for (idx, &pt) in pts.iter().enumerate() {
        let mut lval = 0u8;
        for (c, &ij) in basis_lam.iter().enumerate() {
            lval = f16.add(lval, f16.mul(lam_coeffs[c], eval_basis_f16(f16, pt, ij)));
        }
        if lval != 0 {
            let mut qval = 0u8;
            for (c, &ij) in basis_q.iter().enumerate() {
                qval = f16.add(qval, f16.mul(q_coeffs[c], eval_basis_f16(f16, pt, ij)));
            }
            let f_est = f16.mul(qval, f16.inv(lval));
            let mut row = vec![0u8; k + 1];
            for (ci, &ij) in basis_m.iter().enumerate() {
                row[ci] = eval_basis_f16(f16, pt, ij);
            }
            row[k] = f_est;
            eqs.push(row);
        }
        let _ = idx;
    }
    solve_f16(f16, eqs, k)
}

fn main() {
    println!("=== EXP1: EXACT HASSE-WEIL SATURATION ACROSS F_4, F_9, F_16 MAXIMAL HERMITIAN CURVES ===");
    // 1. F_4 (q=2): y^2 + y = x^3
    let mut pts_f4 = 0usize;
    for x in 0..4u8 {
        let rhs = f4_pow(x, 3);
        for y in 0..4u8 {
            if (f4_pow(y, 2) ^ y) == rhs { pts_f4 += 1; }
        }
    }
    println!("H_2(F_4)  q=2: affine n={} (q^3=8, RS_max=4 -> 2x length!), g=1, Hasse-Weil |H|=n+1={} == q^2+1+2gq={}", pts_f4, pts_f4 + 1, 4 + 1 + 2 * 1 * 2);

    // 2. F_9 (q=3): y^3 + y = x^4
    let mut pts_f9 = 0usize;
    for x in 0..9u8 {
        let rhs = f9_pow(x, 4);
        for y in 0..9u8 {
            if f9_add(f9_pow(y, 3), y) == rhs { pts_f9 += 1; }
        }
    }
    println!("H_3(F_9)  q=3: affine n={} (q^3=27, RS_max=9 -> 3x length!), g=3, Hasse-Weil |H|=n+1={} == q^2+1+2gq={}", pts_f9, pts_f9 + 1, 9 + 1 + 2 * 3 * 3);

    // 3. F_16 (q=4): y^4 + y = x^5
    let f16 = F16::new();
    let pts_f16 = hermitian_f16_points(&f16);
    println!("H_4(F_16) q=4: affine n={} (q^3=64, RS_max=16 -> 4x length!), g=6, Hasse-Weil |H|=n+1={} == q^2+1+2gq={}", pts_f16.len(), pts_f16.len() + 1, 16 + 1 + 2 * 6 * 4);

    println!("\n=== EXP2: F_16 HERMITIAN AG [64, 42, d>=17] ERASURE & BERLEKAMP-WELCH ERROR DECODING ===");
    let m_pole = 47usize;
    let basis = hermitian_f16_basis(m_pole);
    let k = basis.len();
    let d_designed = pts_f16.len() - m_pole;
    println!("H_4(F_16) AG Code: n={} m={} g=6 -> Riemann-Roch k={} (m+1-g={}) | Designed d >= {}", pts_f16.len(), m_pole, k, m_pole + 1 - 6, d_designed);
    assert_eq!(k, 42);
    assert_eq!(d_designed, 17);

    // Encode message over F_16
    let msg: Vec<u8> = (0..k).map(|i| ((i * 5 + 3) % 16) as u8).collect();
    let mut cw = vec![0u8; 64];
    for (p_idx, &pt) in pts_f16.iter().enumerate() {
        let mut acc = 0u8;
        for (c, &ij) in basis.iter().enumerate() {
            acc = f16.add(acc, f16.mul(msg[c], eval_basis_f16(&f16, pt, ij)));
        }
        cw[p_idx] = acc;
    }

    // Head-to-Head Burst Erasure Resilience vs 4x Striped F_16 Reed-Solomon [16, 11, 6]
    // (RS over F_16 is hard-capped at N_max = 16 -> max burst survival = 5!)
    for &burst_len in &[5usize, 8, 12, 16] {
        // Hermitian AG: erase contiguous burst 0..burst_len
        let mut eqs = Vec::new();
        for p_idx in burst_len..64 {
            let mut row = vec![0u8; k + 1];
            for (c, &ij) in basis.iter().enumerate() {
                row[c] = eval_basis_f16(&f16, pts_f16[p_idx], ij);
            }
            row[k] = cw[p_idx];
            eqs.push(row);
        }
        let ag_ok = solve_f16(&f16, eqs, k).map(|r| r == msg).unwrap_or(false);
        let rs_f16_can_survive = burst_len <= 5; // RS [16, 11, 6] hard limit per stripe
        println!(
            "Contiguous Burst={:2} shards: F_16 RS [16,11,6]x4 Survives={:5} | F_16 Hermitian AG [64,42,17] Survives={}",
            burst_len, rs_f16_can_survive, ag_ok
        );
        assert!(ag_ok);
    }

    // Exact Berlekamp-Welch / Riemann-Roch Error-Locator Decoding of t = 5 arbitrary errors!
    let mut corrupted = cw.clone();
    let err_positions = [3usize, 17, 29, 44, 61];
    for (idx, &pos) in err_positions.iter().enumerate() {
        corrupted[pos] ^= ((idx + 5) as u8) & 0x0F;
    }
    let t0 = Instant::now();
    let decoded = ag_berlekamp_welch_decode_f16(&f16, &pts_f16, &basis, m_pole, 5, &corrupted).unwrap();
    let dt_us = t0.elapsed().as_secs_f64() * 1.0e6;
    assert_eq!(decoded, msg);
    println!(
        "Berlekamp-Welch Riemann-Roch Error Decoder (t=5 arbitrary F_16 errors): EXACT RECOVERY in {:.1} us!",
        dt_us
    );
}
