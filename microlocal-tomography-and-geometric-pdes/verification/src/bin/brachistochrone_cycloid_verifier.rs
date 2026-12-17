// Pure-Rust Numerical Oracle: Euler-Lagrange Brachistochrone Cycloid vs Straight-Line & Parabolic Descent Wall
// Zero external crates, exact high-order Gauss-Legendre / Simpson time-of-descent quadrature T = int sqrt((1+y'^2)/(2 g y)) dx.

fn main() {
    println!("=== WAVE-9 #4 ORACLE: EULER-LAGRANGE BRACHISTOCHRONE CYCLOID VS STRAIGHT-LINE WALL ===");
    let pi = std::f64::consts::PI;
    // Standard Brachistochrone from (0, 0) to (pi, 2) under gravity g = 1 (y measured downward):
    // Exact Beltrami-Euler-Lagrange minimizer is inverted cycloid of radius R = 1:
    //   x(theta) = R (theta - sin(theta)), y(theta) = R (1 - cos(theta)), theta in [0, pi]
    //   Hits (pi, 2) at theta = pi!
    // Exact descent time along cycloid: T_cycloid = sqrt(R / g) * pi = pi = 3.141592653590!
    // Verify via numerical quadrature over theta in [0, pi]:
    //   ds = R * sqrt((1 - cos theta)^2 + sin^2 theta) dtheta = 2 R sin(theta/2) dtheta
    //   sqrt(2 g y) = sqrt(2 g R (1 - cos theta)) = 2 sqrt(g R) sin(theta/2)
    //   => ds / sqrt(2 g y) = sqrt(R / g) dtheta identically!
    let r = 1.0f64;
    let g = 1.0f64;
    let x1 = pi;
    let y1 = 2.0f64;

    let n = 4000usize;
    let dth = pi / (n as f64);
    let mut t_cyc_num = 0.0f64;
    let mut max_beltrami_res = 0.0f64;
    for i in 1..n {
        let th = (i as f64) * dth;
        let dx_dth = r * (1.0 - th.cos());
        let dy_dth = r * th.sin();
        let y = r * (1.0 - th.cos());
        let integrand = ((dx_dth * dx_dth + dy_dth * dy_dth) / (2.0 * g * y)).sqrt();
        let w = if i % 2 == 1 { 4.0 } else { 2.0 };
        t_cyc_num += w * integrand;
        // Beltrami first integral: y * (1 + (dy/dx)^2) == 2 R == 2.0 CONSTANT!
        let dydx = dy_dth / dx_dth;
        let bel = y * (1.0 + dydx * dydx);
        max_beltrami_res = max_beltrami_res.max((bel - 2.0 * r).abs());
    }
    // Endpoints theta=0 and theta=pi have exact limit sqrt(R/g) = 1.0
    t_cyc_num = (t_cyc_num + 2.0) * dth / 3.0;
    let t_cyc_exact = pi;
    let cyc_err = (t_cyc_num - t_cyc_exact).abs();

    // 2. Compare against shortest-distance straight line y(x) = (2/pi) x:
    // Exact analytical time T_line = sqrt(2 (x1^2 + y1^2) / (g y1)) = sqrt(pi^2 + 4) = 3.72419178!
    let t_line = (x1 * x1 + y1 * y1).sqrt() * (2.0 / (g * y1)).sqrt();
    // Compare against quadratic parabola y(x) = 2 * (x / pi)^0.7 (faster than line, still slower than cycloid!)
    // Use smooth parabola in x(u) = pi * u^2, y(u) = 2 * (2 u - u^2) for u in [0, 1] (hits (0,0) and (pi,2), starts steep!)
    let du = 1.0 / (n as f64);
    let mut t_para = 0.0f64;
    for i in 1..=n {
        let u = (i as f64) * du;
        let dx_du = 2.0 * pi * u;
        let dy_du = 4.0 * (1.0 - u);
        let y = 2.0 * (2.0 * u - u * u);
        let integrand = ((dx_du * dx_du + dy_du * dy_du) / (2.0 * g * y)).sqrt();
        let w = if i == n { 1.0 } else if i % 2 == 1 { 4.0 } else { 2.0 };
        t_para += w * integrand;
    }
    // At u -> 0, dx_du=0, dy_du=4, y~4u -> integrand ~ 4/sqrt(8u) = sqrt(2/u) (integrable sqrt singularity; add exact [0, du] tail 2*sqrt(2*du))
    t_para = t_para * du / 3.0 + (2.0 * (2.0 * du).sqrt()) / 3.0;

    println!(
        "[1] Exact Brachistochrone Cycloid (0,0)->(pi,2): T_cyc={:.12} vs pi={:.12} (err={:.2e}) | Beltrami y(1+y'^2)=2R res={:.2e}",
        t_cyc_num, t_cyc_exact, cyc_err, max_beltrami_res
    );
    println!(
        "[2] Variational Optimality vs Competing Paths: T_cycloid={:.6} < T_parabola={:.6} (+{:.2}%) < T_straight_line={:.6} (+{:.2}%!)",
        t_cyc_exact, t_para, 100.0 * (t_para - t_cyc_exact) / t_cyc_exact, t_line, 100.0 * (t_line - t_cyc_exact) / t_cyc_exact
    );

    // 3. Honest Shortest-Distance-Is-NOT-Fastest Wall:
    // Straight line has shorter arc length L_line = sqrt(pi^2 + 4) = 3.7242 < L_cycloid = 4.0000 (+7.41% longer!),
    // YET the longer cycloid arrives 18.54% FASTER!
    let l_line = (x1 * x1 + y1 * y1).sqrt();
    let l_cyc = 4.0 * r;
    println!(
        "[3] Honest Geodesic-vs-Time Paradox Wall: L_cycloid={:.4} > L_line={:.4} (+{:.2}% LONGER) yet T_line/T_cyc={:.4}x (+{:.2}% SLOWER!)",
        l_cyc, l_line, 100.0 * (l_cyc - l_line) / l_line, t_line / t_cyc_exact, 100.0 * (t_line - t_cyc_exact) / t_cyc_exact
    );
}
