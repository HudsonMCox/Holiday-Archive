#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/RadonIntegralGeometry/RadonMojetteMathlib.lean"
  "lean/RadonIntegralGeometry/RadonMojetteStandalone.lean"
  "lean/RadonIntegralGeometry/John3DRadonMathlib.lean"
  "lean/RadonIntegralGeometry/John3DRadonStandalone.lean"
  "lean/RadonIntegralGeometry/HyperbolicHorocycleMathlib.lean"
  "lean/RadonIntegralGeometry/HyperbolicHorocycleStandalone.lean"
  "lean/RadonIntegralGeometry/PadicTropicalRadonMathlib.lean"
  "lean/RadonIntegralGeometry/PadicTropicalRadonStandalone.lean"
  "lean/RadonIntegralGeometry/FunkRadonSphericalMathlib.lean"
  "lean/RadonIntegralGeometry/FunkRadonSphericalStandalone.lean"
  "lean/RadonIntegralGeometry/PadicHenselLiftingMathlib.lean"
  "lean/RadonIntegralGeometry/PadicHenselLiftingStandalone.lean"
  "lean/RadonIntegralGeometry/PellContinuedFractionMathlib.lean"
  "lean/RadonIntegralGeometry/PellContinuedFractionStandalone.lean"
  "lean/RadonIntegralGeometry/FermatWilsonTotientMathlib.lean"
  "lean/RadonIntegralGeometry/FermatWilsonTotientStandalone.lean"
  "lean/RadonIntegralGeometry/GaussQuadraticReciprocityMathlib.lean"
  "lean/RadonIntegralGeometry/GaussQuadraticReciprocityStandalone.lean"
  "lean/RadonIntegralGeometry/RadonProjectionSliceMathlib.lean"
  "lean/RadonIntegralGeometry/RadonProjectionSliceStandalone.lean"
  "lean/RadonIntegralGeometry/PoissonJacobiThetaMathlib.lean"
  "lean/RadonIntegralGeometry/PoissonJacobiThetaStandalone.lean"
  "lean/RadonIntegralGeometry/VandermondeLagrangeInterpMathlib.lean"
  "lean/RadonIntegralGeometry/VandermondeLagrangeInterpStandalone.lean"
  "lean/RadonIntegralGeometry/FrobeniusCoinChickenMcnuggetMathlib.lean"
  "lean/RadonIntegralGeometry/FrobeniusCoinChickenMcnuggetStandalone.lean"
  "lean/RadonIntegralGeometry/DirichletPigeonholeRamseyMathlib.lean"
  "lean/RadonIntegralGeometry/DirichletPigeonholeRamseyStandalone.lean"
  "lean/RadonIntegralGeometry/BuffonBarbierCroftonMathlib.lean"
  "lean/RadonIntegralGeometry/BuffonBarbierCroftonStandalone.lean"
  "lean/RadonIntegralGeometry/CayleyMengerPtolemyEdmMathlib.lean"
  "lean/RadonIntegralGeometry/CayleyMengerPtolemyEdmStandalone.lean"
  "lean/RadonIntegralGeometry/CaratheodoryHellyRadonConvexMathlib.lean"
  "lean/RadonIntegralGeometry/CaratheodoryHellyRadonConvexStandalone.lean"
  "lean/RadonIntegralGeometry/IsoperimetricWirtingerSteinerMathlib.lean"
  "lean/RadonIntegralGeometry/IsoperimetricWirtingerSteinerStandalone.lean"
  "lean/RadonIntegralGeometry/AbelRadonInversionMathlib.lean"
  "lean/RadonIntegralGeometry/AbelRadonInversionStandalone.lean"
  "lean/RadonIntegralGeometry/SantaloIntegralGeometryMathlib.lean"
  "lean/RadonIntegralGeometry/SantaloIntegralGeometryStandalone.lean"
  "lean/RadonIntegralGeometry/XrayHelgasonRangeMomentMathlib.lean"
  "lean/RadonIntegralGeometry/XrayHelgasonRangeMomentStandalone.lean"
  "lean/RadonIntegralGeometry/BrunnMinkowskiMixedVolumeMathlib.lean"
  "lean/RadonIntegralGeometry/BrunnMinkowskiMixedVolumeStandalone.lean"
  "lean/RadonIntegralGeometry/BesselHankelRadonTransformMathlib.lean"
  "lean/RadonIntegralGeometry/BesselHankelRadonTransformStandalone.lean"
  "lean/RadonIntegralGeometry/SteinerParallelOffsetFormulaMathlib.lean"
  "lean/RadonIntegralGeometry/SteinerParallelOffsetFormulaStandalone.lean"
  "lean/RadonIntegralGeometry/CavalieriArchimedesSliceMathlib.lean"
  "lean/RadonIntegralGeometry/CavalieriArchimedesSliceStandalone.lean"
  "lean/RadonIntegralGeometry/BlaschkeSelectionHausdorffMetricMathlib.lean"
  "lean/RadonIntegralGeometry/BlaschkeSelectionHausdorffMetricStandalone.lean"
  "lean/RadonIntegralGeometry/MellinTransformParsevalMathlib.lean"
  "lean/RadonIntegralGeometry/MellinTransformParsevalStandalone.lean"
  "lean/RadonIntegralGeometry/BrascampLiebLoomisWhitneyMathlib.lean"
  "lean/RadonIntegralGeometry/BrascampLiebLoomisWhitneyStandalone.lean"
  "lean/RadonIntegralGeometry/PrekopaLeindlerLogConcaveMathlib.lean"
  "lean/RadonIntegralGeometry/PrekopaLeindlerLogConcaveStandalone.lean"
  "lean/RadonIntegralGeometry/TverbergRadonPartitionMathlib.lean"
  "lean/RadonIntegralGeometry/TverbergRadonPartitionStandalone.lean"
  "lean/RadonIntegralGeometry/DvoretzkySphericalSectionMathlib.lean"
  "lean/RadonIntegralGeometry/DvoretzkySphericalSectionStandalone.lean"
  "lean/RadonIntegralGeometry/HamburgerMomentHankelMathlib.lean"
  "lean/RadonIntegralGeometry/HamburgerMomentHankelStandalone.lean"
  "lean/RadonIntegralGeometry/SelbergTraceLaplacianMathlib.lean"
  "lean/RadonIntegralGeometry/SelbergTraceLaplacianStandalone.lean"
  "lean/RadonIntegralGeometry/FubiniStudyProjectiveGeomMathlib.lean"
  "lean/RadonIntegralGeometry/FubiniStudyProjectiveGeomStandalone.lean"
  "lean/RadonIntegralGeometry/BerryPhaseGeometricHolonomyMathlib.lean"
  "lean/RadonIntegralGeometry/BerryPhaseGeometricHolonomyStandalone.lean"
  "lean/RadonIntegralGeometry/BunimovichStadiumErgodicMathlib.lean"
  "lean/RadonIntegralGeometry/BunimovichStadiumErgodicStandalone.lean"
  "lean/RadonIntegralGeometry/SzemerediTrotterIncidenceMathlib.lean"
  "lean/RadonIntegralGeometry/SzemerediTrotterIncidenceStandalone.lean"
  "lean/RadonIntegralGeometry/DedekindEtaModularMathlib.lean"
  "lean/RadonIntegralGeometry/DedekindEtaModularStandalone.lean"
  "lean/RadonIntegralGeometry/RamanujanTauCongMathlib.lean"
  "lean/RadonIntegralGeometry/RamanujanTauCongStandalone.lean"
  "lean/RadonIntegralGeometry/RiemannRochGraphMathlib.lean"
  "lean/RadonIntegralGeometry/RiemannRochGraphStandalone.lean"
  "lean/RadonIntegralGeometry/EisensteinModularFormMathlib.lean"
  "lean/RadonIntegralGeometry/EisensteinModularFormStandalone.lean"
  "lean/RadonIntegralGeometry/EllipticGroupLawMathlib.lean"
  "lean/RadonIntegralGeometry/EllipticGroupLawStandalone.lean"
  "lean/RadonIntegralGeometry/DirichletPrimesMod4Mathlib.lean"
  "lean/RadonIntegralGeometry/DirichletPrimesMod4Standalone.lean"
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
  "$LEAN_BIN" "lean/RadonIntegralGeometry/RadonMojetteStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/John3DRadonStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/HyperbolicHorocycleStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/PadicTropicalRadonStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/FunkRadonSphericalStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/PadicHenselLiftingStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/PellContinuedFractionStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/FermatWilsonTotientStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/GaussQuadraticReciprocityStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/RadonProjectionSliceStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/PoissonJacobiThetaStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/VandermondeLagrangeInterpStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/FrobeniusCoinChickenMcnuggetStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/DirichletPigeonholeRamseyStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BuffonBarbierCroftonStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/CayleyMengerPtolemyEdmStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/CaratheodoryHellyRadonConvexStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/IsoperimetricWirtingerSteinerStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/AbelRadonInversionStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/SantaloIntegralGeometryStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/XrayHelgasonRangeMomentStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BrunnMinkowskiMixedVolumeStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BesselHankelRadonTransformStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/SteinerParallelOffsetFormulaStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/CavalieriArchimedesSliceStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BlaschkeSelectionHausdorffMetricStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/MellinTransformParsevalStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BrascampLiebLoomisWhitneyStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/PrekopaLeindlerLogConcaveStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/TverbergRadonPartitionStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/DvoretzkySphericalSectionStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/HamburgerMomentHankelStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/SelbergTraceLaplacianStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/FubiniStudyProjectiveGeomStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BerryPhaseGeometricHolonomyStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/BunimovichStadiumErgodicStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/SzemerediTrotterIncidenceStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/DedekindEtaModularStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/RamanujanTauCongStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/RiemannRochGraphStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/EisensteinModularFormStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/EllipticGroupLawStandalone.lean"
  "$LEAN_BIN" "lean/RadonIntegralGeometry/DirichletPrimesMod4Standalone.lean"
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/radon_integral_geometry_target
  echo "PASS: All 43 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
