//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Gaiotto-Moore-Neitzke Spectral Networks, Hitchin Twistors & KS Wall-Crossing
#![deny(warnings)]

fn k10(x: f64, y: f64) -> (f64, f64) {
    (x, y / (1.0 + x))
}

fn k01(x: f64, y: f64) -> (f64, f64) {
    (x * (1.0 + y), y)
}

fn k11(x: f64, y: f64) -> (f64, f64) {
    (x * (1.0 + x * y), y / (1.0 + x * y))
}

fn main() {
    // 1. Exact Kontsevich-Soibelman Wall-Crossing Pentagon Identity on cluster torus (R_{>0})^2:
    //    K_{1,0} o K_{0,1} == K_{0,1} o K_{1,1} o K_{1,0}
    let pts = [
        (0.5, 0.7),
        (1.3, 2.1),
        (0.2, 3.4),
        (4.2, 0.3),
        (1.7, 1.9),
        (0.85, 0.45),
    ];
    let mut max_pentagon_err = 0.0f64;
    let mut max_symplectic_err = 0.0f64;
    let eps = 1e-6f64;
    for &(x, y) in &pts {
        let (lx, ly) = {
            let (a, b) = k01(x, y);
            k10(a, b)
        };
        let (rx, ry) = {
            let (a, b) = k10(x, y);
            let (c, d) = k11(a, b);
            k01(c, d)
        };
        max_pentagon_err = max_pentagon_err.max((lx - rx).abs()).max((ly - ry).abs());

        // 2. Verify preservation of cluster symplectic form (dx ^ dy)/(x*y):
        //    det(J) * (x * y) / (lx * ly) == 1
        let (px1, py1) = { let (a, b) = k01(x + eps, y); k10(a, b) };
        let (mx1, my1) = { let (a, b) = k01(x - eps, y); k10(a, b) };
        let (px2, py2) = { let (a, b) = k01(x, y + eps); k10(a, b) };
        let (mx2, my2) = { let (a, b) = k01(x, y - eps); k10(a, b) };
        let dxdx = (px1 - mx1) / (2.0 * eps);
        let dydx = (py1 - my1) / (2.0 * eps);
        let dxdy = (px2 - mx2) / (2.0 * eps);
        let dydy = (py2 - my2) / (2.0 * eps);
        let det_j = dxdx * dydy - dxdy * dydx;
        let symp_ratio = det_j * (x * y) / (lx * ly);
        max_symplectic_err = max_symplectic_err.max((symp_ratio - 1.0).abs());
    }

    assert!(max_pentagon_err < 1e-14);
    assert!(max_symplectic_err < 1e-9);

    println!("{{\n  \"suite\": \"gmn_spectral_network_hitchin_wall_crossing\",\n  \"max_ks_pentagon_wall_crossing_err\": {:.3e},\n  \"max_cluster_symplectic_form_err\": {:.3e},\n  \"all_passed\": true\n}}",
        max_pentagon_err, max_symplectic_err);
}
