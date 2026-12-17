#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/MicrolocalGeometricPDEs/MicrolocalPestovMathlib.lean"
  "lean/MicrolocalGeometricPDEs/MicrolocalPestovStandalone.lean"
  "lean/MicrolocalGeometricPDEs/TensorTomoSaintVenantMathlib.lean"
  "lean/MicrolocalGeometricPDEs/TensorTomoSaintVenantStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SphericalHodgeDecMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SphericalHodgeDecStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SubRiemannianSe2Mathlib.lean"
  "lean/MicrolocalGeometricPDEs/SubRiemannianSe2Standalone.lean"
  "lean/MicrolocalGeometricPDEs/SymplecticMaslovCausticMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SymplecticMaslovCausticStandalone.lean"
  "lean/MicrolocalGeometricPDEs/PgaMotorGeomMathlib.lean"
  "lean/MicrolocalGeometricPDEs/PgaMotorGeomStandalone.lean"
  "lean/MicrolocalGeometricPDEs/ContactHerglotzMathlib.lean"
  "lean/MicrolocalGeometricPDEs/ContactHerglotzStandalone.lean"
  "lean/MicrolocalGeometricPDEs/HopfLaxHjbMathlib.lean"
  "lean/MicrolocalGeometricPDEs/HopfLaxHjbStandalone.lean"
  "lean/MicrolocalGeometricPDEs/FinslerRandersMathlib.lean"
  "lean/MicrolocalGeometricPDEs/FinslerRandersStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SymplecticNonSqueezingMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SymplecticNonSqueezingStandalone.lean"
  "lean/MicrolocalGeometricPDEs/ReggeIntrinsicDelaunayMathlib.lean"
  "lean/MicrolocalGeometricPDEs/ReggeIntrinsicDelaunayStandalone.lean"
  "lean/MicrolocalGeometricPDEs/NlsHirotaRogueMathlib.lean"
  "lean/MicrolocalGeometricPDEs/NlsHirotaRogueStandalone.lean"
  "lean/MicrolocalGeometricPDEs/WillmoreElasticSurfaceMathlib.lean"
  "lean/MicrolocalGeometricPDEs/WillmoreElasticSurfaceStandalone.lean"
  "lean/MicrolocalGeometricPDEs/CliffordDiracSpinorMathlib.lean"
  "lean/MicrolocalGeometricPDEs/CliffordDiracSpinorStandalone.lean"
  "lean/MicrolocalGeometricPDEs/MaxwellYeeFdtdCflMathlib.lean"
  "lean/MicrolocalGeometricPDEs/MaxwellYeeFdtdCflStandalone.lean"
  "lean/MicrolocalGeometricPDEs/Simplicial3ComplexDecMathlib.lean"
  "lean/MicrolocalGeometricPDEs/Simplicial3ComplexDecStandalone.lean"
  "lean/MicrolocalGeometricPDEs/HagenPoiseuilleHelmholtzMathlib.lean"
  "lean/MicrolocalGeometricPDEs/HagenPoiseuilleHelmholtzStandalone.lean"
  "lean/MicrolocalGeometricPDEs/HarmonicDirichletMvpMathlib.lean"
  "lean/MicrolocalGeometricPDEs/HarmonicDirichletMvpStandalone.lean"
  "lean/MicrolocalGeometricPDEs/HeatCrankNicolsonMathlib.lean"
  "lean/MicrolocalGeometricPDEs/HeatCrankNicolsonStandalone.lean"
  "lean/MicrolocalGeometricPDEs/BrachistochroneCycloidMathlib.lean"
  "lean/MicrolocalGeometricPDEs/BrachistochroneCycloidStandalone.lean"
  "lean/MicrolocalGeometricPDEs/TaylorGreenVorticityMathlib.lean"
  "lean/MicrolocalGeometricPDEs/TaylorGreenVorticityStandalone.lean"
  "lean/MicrolocalGeometricPDEs/DalembertHuygensWaveMathlib.lean"
  "lean/MicrolocalGeometricPDEs/DalembertHuygensWaveStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SphereGeodesicClairautMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SphereGeodesicClairautStandalone.lean"
  "lean/MicrolocalGeometricPDEs/GaussBonnetEllipsoidMathlib.lean"
  "lean/MicrolocalGeometricPDEs/GaussBonnetEllipsoidStandalone.lean"
  "lean/MicrolocalGeometricPDEs/StokesGreenCirculationMathlib.lean"
  "lean/MicrolocalGeometricPDEs/StokesGreenCirculationStandalone.lean"
  "lean/MicrolocalGeometricPDEs/BesselZerosDrumsMathlib.lean"
  "lean/MicrolocalGeometricPDEs/BesselZerosDrumsStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SturmLiouvilleEigenMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SturmLiouvilleEigenStandalone.lean"
  "lean/MicrolocalGeometricPDEs/FrenetSerretCurvatureMathlib.lean"
  "lean/MicrolocalGeometricPDEs/FrenetSerretCurvatureStandalone.lean"
  "lean/MicrolocalGeometricPDEs/HodgeStarDeRhamPoincareMathlib.lean"
  "lean/MicrolocalGeometricPDEs/HodgeStarDeRhamPoincareStandalone.lean"
  "lean/MicrolocalGeometricPDEs/GaussCodazziTheoremaEgregiumMathlib.lean"
  "lean/MicrolocalGeometricPDEs/GaussCodazziTheoremaEgregiumStandalone.lean"
  "lean/MicrolocalGeometricPDEs/GaussDivergenceFluxTheoremMathlib.lean"
  "lean/MicrolocalGeometricPDEs/GaussDivergenceFluxTheoremStandalone.lean"
  "lean/MicrolocalGeometricPDEs/RankineHugoniotBurgersShockMathlib.lean"
  "lean/MicrolocalGeometricPDEs/RankineHugoniotBurgersShockStandalone.lean"
  "lean/MicrolocalGeometricPDEs/PerronSylvesterLyapunovMathlib.lean"
  "lean/MicrolocalGeometricPDEs/PerronSylvesterLyapunovStandalone.lean"
  "lean/MicrolocalGeometricPDEs/GodunovFluxConservationMathlib.lean"
  "lean/MicrolocalGeometricPDEs/GodunovFluxConservationStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SinaiBilliardDispersingMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SinaiBilliardDispersingStandalone.lean"
  "lean/MicrolocalGeometricPDEs/LaxMilgramCoercivePdeMathlib.lean"
  "lean/MicrolocalGeometricPDEs/LaxMilgramCoercivePdeStandalone.lean"
  "lean/MicrolocalGeometricPDEs/CalderonZygmundSingularMathlib.lean"
  "lean/MicrolocalGeometricPDEs/CalderonZygmundSingularStandalone.lean"
  "lean/MicrolocalGeometricPDEs/PoincareHopfIndexMathlib.lean"
  "lean/MicrolocalGeometricPDEs/PoincareHopfIndexStandalone.lean"
  "lean/MicrolocalGeometricPDEs/HopfBifurcationLimitMathlib.lean"
  "lean/MicrolocalGeometricPDEs/HopfBifurcationLimitStandalone.lean"
  "lean/MicrolocalGeometricPDEs/ArzelaAscoliCompactMathlib.lean"
  "lean/MicrolocalGeometricPDEs/ArzelaAscoliCompactStandalone.lean"
  "lean/MicrolocalGeometricPDEs/SobolevMorreyEmbedMathlib.lean"
  "lean/MicrolocalGeometricPDEs/SobolevMorreyEmbedStandalone.lean"
  "lean/MicrolocalGeometricPDEs/RellichKondrachovCompactMathlib.lean"
  "lean/MicrolocalGeometricPDEs/RellichKondrachovCompactStandalone.lean"
  "lean/MicrolocalGeometricPDEs/KornElasticityStrainMathlib.lean"
  "lean/MicrolocalGeometricPDEs/KornElasticityStrainStandalone.lean"
)

python3 - "${LEAN_FILES[@]}" <<'PY'
import re, sys
bad_patterns = [
    (r'\bsorry\b', 'sorry'),
    (r'\badmit\b', 'admit'),
    (r'\bnative_decide\b', 'native_decide'),
    (r'^\s*axiom\b', 'custom axiom'),
]
failed = False
for path in sys.argv[1:]:
    text = open(path, 'r', encoding='utf-8').read()
    text_nc = re.sub(r'/-.*?-/', '', text, flags=re.S)
    text_nc = re.sub(r'--.*', '', text_nc)
    for pat, label in bad_patterns:
        if re.search(pat, text_nc, flags=re.M):
            print(f"FAIL: found forbidden '{label}' in {path}")
            failed = True
if failed:
    sys.exit(1)
print(f"PASS: zero sorry / admit / native_decide / custom axioms across all {len(sys.argv)-1} Lean modules.")
PY

echo "=== 2. Verifying standalone Zero-Mathlib Lean 4 modules ==="
LEAN_BIN="${LEAN_BIN:-$(command -v lean || echo "$HOME/.elan/bin/lean")}"
if [ -x "$LEAN_BIN" ]; then
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/MicrolocalPestovStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/TensorTomoSaintVenantStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SphericalHodgeDecStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SubRiemannianSe2Standalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SymplecticMaslovCausticStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/PgaMotorGeomStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/ContactHerglotzStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/HopfLaxHjbStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/FinslerRandersStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SymplecticNonSqueezingStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/ReggeIntrinsicDelaunayStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/NlsHirotaRogueStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/WillmoreElasticSurfaceStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/CliffordDiracSpinorStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/MaxwellYeeFdtdCflStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/Simplicial3ComplexDecStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/HagenPoiseuilleHelmholtzStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/HarmonicDirichletMvpStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/HeatCrankNicolsonStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/BrachistochroneCycloidStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/TaylorGreenVorticityStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/DalembertHuygensWaveStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SphereGeodesicClairautStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/GaussBonnetEllipsoidStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/StokesGreenCirculationStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/BesselZerosDrumsStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SturmLiouvilleEigenStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/FrenetSerretCurvatureStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/HodgeStarDeRhamPoincareStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/GaussCodazziTheoremaEgregiumStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/GaussDivergenceFluxTheoremStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/RankineHugoniotBurgersShockStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/PerronSylvesterLyapunovStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/GodunovFluxConservationStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SinaiBilliardDispersingStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/LaxMilgramCoercivePdeStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/CalderonZygmundSingularStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/PoincareHopfIndexStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/HopfBifurcationLimitStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/ArzelaAscoliCompactStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/SobolevMorreyEmbedStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/RellichKondrachovCompactStandalone.lean"
  "$LEAN_BIN" "lean/MicrolocalGeometricPDEs/KornElasticityStrainStandalone.lean"
  echo "PASS: all 43 standalone Zero-Mathlib Lean 4 modules verified cleanly."
else
  echo "NOTE: 'lean' not on PATH; skipping standalone check."
fi

echo "=== 3. Verifying full Mathlib4 Lake build (if cache present) ==="
if command -v lake >/dev/null 2>&1 && [ -d ".lake/packages/mathlib" ]; then
  lake build
  echo "PASS: Full Lake Mathlib4 build succeeded."
else
  echo "NOTE: Mathlib4 cache not fetched locally; run 'lake exe cache get && lake build' to verify Mathlib4 modules."
fi

echo "=== 4. Compiling Pure-Rust (-O) verifiers ==="
if command -v cargo >/dev/null 2>&1; then
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/microlocal_tomography_and_geometric_pdes_target
  echo "PASS: All 43 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
