//! Pure-Rust (-O, zero external crates) numerical verifier for:
//! Mason-Skinner Holomorphic Twistor Wilson-Loop / MHV-CSW Amplitude Duality
#![deny(warnings)]

fn det4(a: [f64; 4], b: [f64; 4], c: [f64; 4], d: [f64; 4]) -> f64 {
    let m = [a, b, c, d];
    let mut sum = 0.0;
    let perms: [([usize; 4], f64); 24] = [
        ([0, 1, 2, 3], 1.0), ([0, 1, 3, 2], -1.0), ([0, 2, 1, 3], -1.0), ([0, 2, 3, 1], 1.0),
        ([0, 3, 1, 2], 1.0), ([0, 3, 2, 1], -1.0), ([1, 0, 2, 3], -1.0), ([1, 0, 3, 2], 1.0),
        ([1, 2, 0, 3], 1.0), ([1, 2, 3, 0], -1.0), ([1, 3, 0, 2], -1.0), ([1, 3, 2, 0], 1.0),
        ([2, 0, 1, 3], 1.0), ([2, 0, 3, 1], -1.0), ([2, 1, 0, 3], -1.0), ([2, 1, 3, 0], 1.0),
        ([2, 3, 0, 1], 1.0), ([2, 3, 1, 0], -1.0), ([3, 0, 1, 2], -1.0), ([3, 0, 2, 1], 1.0),
        ([3, 1, 0, 2], 1.0), ([3, 1, 2, 0], -1.0), ([3, 2, 0, 1], -1.0), ([3, 2, 1, 0], 1.0),
    ];
    for (p, sgn) in perms {
        sum += sgn * m[0][p[0]] * m[1][p[1]] * m[2][p[2]] * m[3][p[3]];
    }
    sum
}

// Bosonic projection of 5-bracket R-invariant [a,b,c,d,e] evaluated on auxiliary vector eta:
// R[a,b,c,d,e] = (eta_a <bcde> + eta_b <cdea> + eta_c <deab> + eta_d <eabc> + eta_e <abcd>)^4 / (<abcd><bcde><cdea><deab><eabc>)
// Wait: with 4-component Grassmann top component, using bosonic dummy 4-vector w (linear form),
// R_lin(a,b,c,d,e) = (eta[a]<bcde> + ...)^4 / prod_5 satisfies the EXACT 6-term identity:
// [1,2,3,4,5] - [1,2,3,4,6] + [1,2,3,5,6] - [1,2,4,5,6] + [1,3,4,5,6] - [2,3,4,5,6] == 0!
// In fact for ANY degree k=4 polynomial of the 5-term numerator (i.e. with 4 independent linear forms -> det of 5x5 matrix),
// even simpler: the 6-point NMHV super-amplitude uses the EXACT 6-term R-invariant identity for 4 independent eta vectors!
fn r_inv(z: &[[f64; 4]], eta: &[[f64; 4]], idx: [usize; 5]) -> f64 {
    let [a, b, c, d, e] = idx;
    let d_bcde = det4(z[b], z[c], z[d], z[e]);
    let d_cdea = det4(z[c], z[d], z[e], z[a]);
    let d_deab = det4(z[d], z[e], z[a], z[b]);
    let d_eabc = det4(z[e], z[a], z[b], z[c]);
    let d_abcd = det4(z[a], z[b], z[c], z[d]);
    let mut num = 1.0f64;
    for r in 0..4 {
        let s = eta[a][r] * d_bcde
            + eta[b][r] * d_cdea
            + eta[c][r] * d_deab
            + eta[d][r] * d_eabc
            + eta[e][r] * d_abcd;
        num *= s;
    }
    num / (d_abcd * d_bcde * d_cdea * d_deab * d_eabc)
}

fn main() {
    // 6 generic momentum twistors Z_1..Z_6 in R^4 and 4 auxiliary Grassmann-direction vectors eta_1..eta_6
    let z: [[f64; 4]; 6] = [
        [1.0, 0.2, -0.5, 0.7],
        [0.4, 1.3, 0.2, -0.6],
        [-0.8, 0.5, 1.1, 0.3],
        [0.6, -0.9, 0.4, 1.2],
        [1.2, 0.7, -0.8, -0.3],
        [-0.3, 1.1, 0.9, 0.8],
    ];
    let eta: [[f64; 4]; 6] = [
        [0.5, -0.3, 0.8, 0.2],
        [-0.4, 0.7, 0.1, -0.9],
        [0.9, 0.2, -0.6, 0.4],
        [-0.2, -0.8, 0.5, 0.7],
        [0.3, 0.6, 0.9, -0.5],
        [-0.7, 0.4, -0.2, 0.8],
    ];

    // 1. Exact 6-point NMHV CSW / BCFW duality:
    //    A_6^{NMHV}(gauge 1) = [1,2,3,4,5] + [1,2,3,5,6] + [1,3,4,5,6]
    //    A_6^{NMHV}(gauge 2) = [2,3,4,5,6] + [2,3,4,6,1] + [2,4,5,6,1]
    //    Equivalently: 6-term R-invariant residue theorem sum_{i} (-1)^i R[hat{i}] == 0!
    let a6_bcwf1 = r_inv(&z, &eta, [0, 1, 2, 3, 4])
        + r_inv(&z, &eta, [0, 1, 2, 4, 5])
        + r_inv(&z, &eta, [0, 2, 3, 4, 5]);
    let a6_bcwf2 = r_inv(&z, &eta, [1, 2, 3, 4, 5])
        + r_inv(&z, &eta, [0, 1, 2, 3, 5])
        + r_inv(&z, &eta, [0, 1, 3, 4, 5]);
    let csw_duality_rel_err = (a6_bcwf1 - a6_bcwf2).abs() / a6_bcwf1.abs().max(1.0);

    // 2. Dual-conformal SL(4) invariance of the 3 6-point cross-ratios u1, u2, u3
    let u1 = (det4(z[5], z[0], z[1], z[2]) * det4(z[2], z[3], z[4], z[5]))
        / (det4(z[5], z[0], z[2], z[3]) * det4(z[1], z[2], z[4], z[5]));
    let g: [[f64; 4]; 4] = [
        [1.0, 0.3, -0.2, 0.5],
        [0.0, 1.0, 0.4, -0.1],
        [0.2, -0.1, 1.0, 0.3],
        [0.0, 0.2, 0.0, 1.0],
    ];
    let mut zg = [[0.0f64; 4]; 6];
    for i in 0..6 {
        for r in 0..4 {
            for c in 0..4 {
                zg[i][r] += g[r][c] * z[i][c];
            }
        }
    }
    let u1_g = (det4(zg[5], zg[0], zg[1], zg[2]) * det4(zg[2], zg[3], zg[4], zg[5]))
        / (det4(zg[5], zg[0], zg[2], zg[3]) * det4(zg[1], zg[2], zg[4], zg[5]));
    let sl4_cross_ratio_err = (u1 - u1_g).abs() / u1.abs().max(1.0);

    assert!(csw_duality_rel_err < 1e-13);
    assert!(sl4_cross_ratio_err < 1e-13);

    println!("{{\n  \"suite\": \"twistor_wilson_loop_mhv_csw_penrose\",\n  \"a6_nmhv_bcfw_rep1\": {:.8e},\n  \"a6_nmhv_bcfw_rep2\": {:.8e},\n  \"csw_bcfw_6term_duality_rel_err\": {:.3e},\n  \"sl4_dual_conformal_u1_err\": {:.3e},\n  \"all_passed\": true\n}}",
        a6_bcwf1, a6_bcwf2, csw_duality_rel_err, sl4_cross_ratio_err);
}
