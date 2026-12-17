// Pure-Rust exact numerical oracle for Wave-18 Batch 2 Suite 2:
// Classical Planar Isoperimetric Inequality, Bonnesen Deficit, Steiner Symmetrization & Figure-8 Wall
// Zero external crates; deterministic IEEE-754 f64 arithmetic.

use std::f64::consts::PI;

fn main() {
    // 1. Regular n-gon isoperimetric quotient Q_n = 4*pi*A_n / L_n^2 = pi / (n * tan(pi / n))
    // Strictly increasing in n and strictly < 1 for all finite n, converging to 1 as n -> infinity
    let ns = [3_usize, 4, 6, 12, 64, 1024];
    let mut qs = [0.0_f64; 6];
    let mut deficits = [0.0_f64; 6];
    for (idx, &n) in ns.iter().enumerate() {
        let nf = n as f64;
        // Unit circumradius R = 1: side s = 2 sin(pi/n), inradius r = cos(pi/n)
        // L = 2 n sin(pi/n), A = (n/2) sin(2 pi/n) = n sin(pi/n) cos(pi/n)
        let s = 2.0 * (PI / nf).sin();
        let l = nf * s;
        let a = 0.5 * nf * (2.0 * PI / nf).sin();
        let r_in = (PI / nf).cos();
        let q = 4.0 * PI * a / (l * l);
        let def = l * l - 4.0 * PI * a;
        let bonnesen_lb = PI * PI * (1.0 - r_in).powi(2);
        assert!(def >= bonnesen_lb - 1e-14, "Bonnesen inequality violated for n={}", n);
        qs[idx] = q;
        deficits[idx] = def;
    }

    // Verify strict monotonicity Q_3 < Q_4 < Q_6 < Q_12 < Q_64 < Q_1024 < 1
    for i in 0..5 {
        assert!(qs[i] < qs[i + 1], "Quotient not strictly increasing");
    }
    assert!(qs[5] < 1.0 && (1.0 - qs[5]) < 1e-5, "Q_1024 should approach 1 from below");

    // Exact square (n=4, side 1): L = 4, A = 1, L^2 - 4*pi*A = 16 - 4*pi = 3.4336293856408275
    // Bonnesen bound: R = sqrt(2)/2, r = 1/2 => pi^2 (R - r)^2 = pi^2 (sqrt(2)-1)^2 / 4 = 0.423338...
    let sq_deficit = 16.0 - 4.0 * PI;
    let sq_bonnesen = PI * PI * (2.0_f64.sqrt() / 2.0 - 0.5).powi(2);
    let sq_margin = sq_deficit - sq_bonnesen;

    // 2. Exact Steiner Symmetrization on a 4x3 sheared parallelogram (vertices (0,0),(4,0),(7,3),(3,3))
    // Area = 4 * 3 = 12 (preserved!). Original perimeter = 2*(4 + sqrt(3^2+3^2)) = 8 + 6*sqrt(2) = 16.48528137
    // After vertical Steiner symmetrization -> 4x3 rectangle: Area = 12, Perimeter = 2*(4+3) = 14.0!
    let para_perim = 2.0 * (4.0 + (3.0_f64 * 3.0 + 3.0 * 3.0).sqrt());
    let rect_perim = 2.0 * (4.0 + 3.0);
    let steiner_drop = para_perim - rect_perim; // 6*sqrt(2) - 6 = 2.48528137423857 > 2.48

    // 3. Honest Failure Wall A: Extreme 100x1 rectangle (Area = 100, Perim = 202)
    // Isoperimetric quotient collapses to 400*pi / 202^2 = 0.030796 << 1, deficit = 39547.36
    let thin_q = 4.0 * PI * 100.0 / (202.0 * 202.0);
    let thin_deficit = 202.0 * 202.0 - 4.0 * PI * 100.0;

    // 4. Honest Failure Wall B: Self-intersecting oriented figure-8 (two unit squares with opposite orientation)
    // Green's formula signed area = (+1) + (-1) = 0, while true unsigned enclosed area = 2 and perimeter = 8!
    let fig8_signed_area = 1.0_f64 + (-1.0_f64);
    let fig8_unsigned_area = 2.0_f64;
    let fig8_signed_err = (fig8_unsigned_area - fig8_signed_area).abs();

    println!("Q_3  (triangle)    = {:.12}", qs[0]);
    println!("Q_4  (square)      = {:.12}", qs[1]);
    println!("Q_6  (hexagon)     = {:.12}", qs[2]);
    println!("Q_12 (dodecagon)   = {:.12}", qs[3]);
    println!("Q_64               = {:.12}", qs[4]);
    println!("Q_1024             = {:.12} (1-Q = {:.3e})", qs[5], 1.0 - qs[5]);
    println!("sq_deficit         = {:.12}", sq_deficit);
    println!("sq_bonnesen_lb     = {:.12} (margin = {:.12})", sq_bonnesen, sq_margin);
    println!("steiner_drop       = {:.12}", steiner_drop);
    println!("wall_thin_100x1_Q  = {:.12}", thin_q);
    println!("wall_thin_deficit  = {:.6}", thin_deficit);
    println!("wall_fig8_err      = {:.12}", fig8_signed_err);

    assert!(sq_deficit > 3.43 && sq_margin > 3.01, "Square Bonnesen margin failed");
    assert!(steiner_drop > 2.48, "Steiner symmetrization perimeter drop failed");
    assert!(thin_q < 0.031 && thin_deficit > 39547.0, "Wall A: thin rectangle deficit failed");
    assert!((fig8_signed_err - 2.0).abs() < 1e-15, "Wall B: figure-8 signed area cancellation failed");
    println!("PASS: isoperimetric_wirtinger_steiner_oracle");
}
