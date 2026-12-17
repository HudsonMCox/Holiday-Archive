fn main() {
    // 1. Szemeredi-Trotter point-line incidence bound in R^2:
    // Grid P = {0..N-1} x {0..N-1} (n = N^2), lines y = a*x + b with a in {0, 1, 2, 3}, b in {-3*N..N}
    // keeping only rich lines with >= 2 grid points.
    let mut ratios = Vec::new();
    for &n_side in &[8i32, 12, 16] {
        let n_pts = (n_side * n_side) as usize;
        let mut m_lines = 0usize;
        let mut inc = 0usize;
        for a in 0..=3i32 {
            for b in (-3 * n_side)..=n_side {
                let mut cnt = 0usize;
                for x in 0..n_side {
                    let y = a * x + b;
                    if y >= 0 && y < n_side {
                        cnt += 1;
                    }
                }
                if cnt >= 2 {
                    m_lines += 1;
                    inc += cnt;
                }
            }
        }
        let st_scale = ((n_pts * m_lines) as f64).powf(2.0 / 3.0) + (n_pts as f64) + (m_lines as f64);
        ratios.push((inc, n_pts, m_lines, (inc as f64) / st_scale));
    }
    let max_real_ratio = ratios.iter().map(|r| r.3).fold(0.0_f64, f64::max);

    // 2. Honest Failure Wall: Finite-Field Projective Plane PG(2, F_p) violates real R^2 O((nm)^{2/3}) exponent!
    // In PG(2, F_p): n = m = p^2 + p + 1, each line contains p + 1 points => I = (p^2 + p + 1)(p + 1) ~ n^{3/2}!
    // Verify explicitly by enumerating ALL points & lines of PG(2, F_7) (n = m = 57, I = 57 * 8 = 456)!
    let p_enum = 7i32;
    let mut pts_pg = Vec::new();
    // Canonical projective representatives [x : y : z] with first nonzero entry = 1
    for x in 0..p_enum {
        for y in 0..p_enum {
            for z in 0..p_enum {
                let canon = (x == 1) || (x == 0 && y == 1) || (x == 0 && y == 0 && z == 1);
                if canon { pts_pg.push((x, y, z)); }
            }
        }
    }
    let mut inc_pg7 = 0usize;
    for &(lx, ly, lz) in &pts_pg {
        for &(px, py, pz) in &pts_pg {
            if (lx * px + ly * py + lz * pz) % p_enum == 0 {
                inc_pg7 += 1;
            }
        }
    }
    let pg7_exact = (p_enum * p_enum + p_enum + 1) as usize * ((p_enum + 1) as usize); // 57 * 8 = 456

    // Ratio I / n^{4/3} in PG(2, F_p) diverges as p^{1/3}: p=7 -> 2.08, p=101 -> 4.68, p=1009 -> 10.03!
    let pg_ratio = |p: f64| -> f64 {
        let n = p * p + p + 1.0;
        let inc_p = n * (p + 1.0);
        inc_p / n.powf(4.0 / 3.0)
    };
    let r_p7 = pg_ratio(7.0);
    let r_p101 = pg_ratio(101.0);
    let r_p1009 = pg_ratio(1009.0);

    println!(
        "SZEMEREDI_TROTTER_ORACLE: real_ratios=[{:.4},{:.4},{:.4}] max_real={:.4} pg7_pts={} pg7_inc={} wall_pg_ratios=[{:.4},{:.4},{:.4}]",
        ratios[0].3, ratios[1].3, ratios[2].3, max_real_ratio, pts_pg.len(), inc_pg7, r_p7, r_p101, r_p1009
    );

    assert!(max_real_ratio < 0.70);
    assert_eq!(pts_pg.len(), 57);
    assert_eq!(inc_pg7, pg7_exact);
    assert!(r_p7 > 2.0 && r_p101 > 4.6 && r_p1009 > 10.0);
    println!("SZEMEREDI_TROTTER_INCIDENCE_ORACLE_PASS");
}
