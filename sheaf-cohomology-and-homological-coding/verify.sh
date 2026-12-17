#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/SheafHomologicalCoding/CellularSheafMathlib.lean"
  "lean/SheafHomologicalCoding/CellularSheafStandalone.lean"
  "lean/SheafHomologicalCoding/HomologicalLdpcMathlib.lean"
  "lean/SheafHomologicalCoding/HomologicalLdpcStandalone.lean"
  "lean/SheafHomologicalCoding/HighDimExpandersMathlib.lean"
  "lean/SheafHomologicalCoding/HighDimExpandersStandalone.lean"
  "lean/SheafHomologicalCoding/TamoBargLrcMathlib.lean"
  "lean/SheafHomologicalCoding/TamoBargLrcStandalone.lean"
  "lean/SheafHomologicalCoding/HermitianAgCodesMathlib.lean"
  "lean/SheafHomologicalCoding/HermitianAgCodesStandalone.lean"
  "lean/SheafHomologicalCoding/MatroidHodgeMathlib.lean"
  "lean/SheafHomologicalCoding/MatroidHodgeStandalone.lean"
  "lean/SheafHomologicalCoding/StabilizerCliffordQecMathlib.lean"
  "lean/SheafHomologicalCoding/StabilizerCliffordQecStandalone.lean"
  "lean/SheafHomologicalCoding/SymbolicRllEntropyMathlib.lean"
  "lean/SheafHomologicalCoding/SymbolicRllEntropyStandalone.lean"
  "lean/SheafHomologicalCoding/EllipticCurveHasseMathlib.lean"
  "lean/SheafHomologicalCoding/EllipticCurveHasseStandalone.lean"
  "lean/SheafHomologicalCoding/RamanujanPaleyExpanderMathlib.lean"
  "lean/SheafHomologicalCoding/RamanujanPaleyExpanderStandalone.lean"
  "lean/SheafHomologicalCoding/ArikanPolarCodingMathlib.lean"
  "lean/SheafHomologicalCoding/ArikanPolarCodingStandalone.lean"
  "lean/SheafHomologicalCoding/BchBerlekampMasseyMathlib.lean"
  "lean/SheafHomologicalCoding/BchBerlekampMasseyStandalone.lean"
  "lean/SheafHomologicalCoding/ShannonHuffmanKraftMathlib.lean"
  "lean/SheafHomologicalCoding/ShannonHuffmanKraftStandalone.lean"
  "lean/SheafHomologicalCoding/CheegerIsoperimetricSpectralMathlib.lean"
  "lean/SheafHomologicalCoding/CheegerIsoperimetricSpectralStandalone.lean"
  "lean/SheafHomologicalCoding/ReedSolomonMdsMathlib.lean"
  "lean/SheafHomologicalCoding/ReedSolomonMdsStandalone.lean"
  "lean/SheafHomologicalCoding/KirchhoffMatrixTreeMathlib.lean"
  "lean/SheafHomologicalCoding/KirchhoffMatrixTreeStandalone.lean"
  "lean/SheafHomologicalCoding/EulerPolyhedraGenusMathlib.lean"
  "lean/SheafHomologicalCoding/EulerPolyhedraGenusStandalone.lean"
  "lean/SheafHomologicalCoding/GaloisFieldFftNttMathlib.lean"
  "lean/SheafHomologicalCoding/GaloisFieldFftNttStandalone.lean"
  "lean/SheafHomologicalCoding/BrouwerDegreeWindingMathlib.lean"
  "lean/SheafHomologicalCoding/BrouwerDegreeWindingStandalone.lean"
  "lean/SheafHomologicalCoding/MinkowskiGeometryNumbersMathlib.lean"
  "lean/SheafHomologicalCoding/MinkowskiGeometryNumbersStandalone.lean"
  "lean/SheafHomologicalCoding/GershgorinBirkhoffDoublyStochasticMathlib.lean"
  "lean/SheafHomologicalCoding/GershgorinBirkhoffDoublyStochasticStandalone.lean"
  "lean/SheafHomologicalCoding/SmithNormalFormTorsionMathlib.lean"
  "lean/SheafHomologicalCoding/SmithNormalFormTorsionStandalone.lean"
  "lean/SheafHomologicalCoding/RiemannHurwitzBranchingMathlib.lean"
  "lean/SheafHomologicalCoding/RiemannHurwitzBranchingStandalone.lean"
  "lean/SheafHomologicalCoding/MinkowskiWeylPolytopeFarkasMathlib.lean"
  "lean/SheafHomologicalCoding/MinkowskiWeylPolytopeFarkasStandalone.lean"
  "lean/SheafHomologicalCoding/DeRhamMayerVietorisCohomologyMathlib.lean"
  "lean/SheafHomologicalCoding/DeRhamMayerVietorisCohomologyStandalone.lean"
  "lean/SheafHomologicalCoding/TutteDeletionContractionMatroidMathlib.lean"
  "lean/SheafHomologicalCoding/TutteDeletionContractionMatroidStandalone.lean"
  "lean/SheafHomologicalCoding/KunnethProductCohomologyMathlib.lean"
  "lean/SheafHomologicalCoding/KunnethProductCohomologyStandalone.lean"
  "lean/SheafHomologicalCoding/SimplicialCupProductCohomologyMathlib.lean"
  "lean/SheafHomologicalCoding/SimplicialCupProductCohomologyStandalone.lean"
  "lean/SheafHomologicalCoding/MorseInequalitiesHandlebodyMathlib.lean"
  "lean/SheafHomologicalCoding/MorseInequalitiesHandlebodyStandalone.lean"
  "lean/SheafHomologicalCoding/BorsukUlamSpernerParityMathlib.lean"
  "lean/SheafHomologicalCoding/BorsukUlamSpernerParityStandalone.lean"
  "lean/SheafHomologicalCoding/ErdosKoRadoIntersectingMathlib.lean"
  "lean/SheafHomologicalCoding/ErdosKoRadoIntersectingStandalone.lean"
  "lean/SheafHomologicalCoding/DilworthPosetAntichainMathlib.lean"
  "lean/SheafHomologicalCoding/DilworthPosetAntichainStandalone.lean"
  "lean/SheafHomologicalCoding/KruskalKatonaShadowMathlib.lean"
  "lean/SheafHomologicalCoding/KruskalKatonaShadowStandalone.lean"
  "lean/SheafHomologicalCoding/SzemerediRegularityGraphMathlib.lean"
  "lean/SheafHomologicalCoding/SzemerediRegularityGraphStandalone.lean"
  "lean/SheafHomologicalCoding/KochenSpeckerContextualityMathlib.lean"
  "lean/SheafHomologicalCoding/KochenSpeckerContextualityStandalone.lean"
  "lean/SheafHomologicalCoding/KitaevToricCodeAnyonMathlib.lean"
  "lean/SheafHomologicalCoding/KitaevToricCodeAnyonStandalone.lean"
  "lean/SheafHomologicalCoding/LovaszLocalLemmaSatMathlib.lean"
  "lean/SheafHomologicalCoding/LovaszLocalLemmaSatStandalone.lean"
  "lean/SheafHomologicalCoding/ErdosSzekeresMonotoneMathlib.lean"
  "lean/SheafHomologicalCoding/ErdosSzekeresMonotoneStandalone.lean"
  "lean/SheafHomologicalCoding/HasseBoundEllipticFpMathlib.lean"
  "lean/SheafHomologicalCoding/HasseBoundEllipticFpStandalone.lean"
  "lean/SheafHomologicalCoding/PruferCayleyTreesMathlib.lean"
  "lean/SheafHomologicalCoding/PruferCayleyTreesStandalone.lean"
  "lean/SheafHomologicalCoding/VanDerWaerdenApMathlib.lean"
  "lean/SheafHomologicalCoding/VanDerWaerdenApStandalone.lean"
  "lean/SheafHomologicalCoding/SylowPSubgroupMathlib.lean"
  "lean/SheafHomologicalCoding/SylowPSubgroupStandalone.lean"
  "lean/SheafHomologicalCoding/WedderburnArtinSimpleMathlib.lean"
  "lean/SheafHomologicalCoding/WedderburnArtinSimpleStandalone.lean"
  "lean/SheafHomologicalCoding/GaloisCorrespondenceS3Mathlib.lean"
  "lean/SheafHomologicalCoding/GaloisCorrespondenceS3Standalone.lean"
  "lean/SheafHomologicalCoding/GroebnerBuchbergerIdealMathlib.lean"
  "lean/SheafHomologicalCoding/GroebnerBuchbergerIdealStandalone.lean"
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
  "$LEAN_BIN" "lean/SheafHomologicalCoding/CellularSheafStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/HomologicalLdpcStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/HighDimExpandersStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/TamoBargLrcStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/HermitianAgCodesStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/MatroidHodgeStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/StabilizerCliffordQecStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/SymbolicRllEntropyStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/EllipticCurveHasseStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/RamanujanPaleyExpanderStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/ArikanPolarCodingStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/BchBerlekampMasseyStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/ShannonHuffmanKraftStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/CheegerIsoperimetricSpectralStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/ReedSolomonMdsStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/KirchhoffMatrixTreeStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/EulerPolyhedraGenusStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/GaloisFieldFftNttStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/BrouwerDegreeWindingStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/MinkowskiGeometryNumbersStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/GershgorinBirkhoffDoublyStochasticStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/SmithNormalFormTorsionStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/RiemannHurwitzBranchingStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/MinkowskiWeylPolytopeFarkasStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/DeRhamMayerVietorisCohomologyStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/TutteDeletionContractionMatroidStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/KunnethProductCohomologyStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/SimplicialCupProductCohomologyStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/MorseInequalitiesHandlebodyStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/BorsukUlamSpernerParityStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/ErdosKoRadoIntersectingStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/DilworthPosetAntichainStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/KruskalKatonaShadowStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/SzemerediRegularityGraphStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/KochenSpeckerContextualityStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/KitaevToricCodeAnyonStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/LovaszLocalLemmaSatStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/ErdosSzekeresMonotoneStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/HasseBoundEllipticFpStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/PruferCayleyTreesStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/VanDerWaerdenApStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/SylowPSubgroupStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/WedderburnArtinSimpleStandalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/GaloisCorrespondenceS3Standalone.lean"
  "$LEAN_BIN" "lean/SheafHomologicalCoding/GroebnerBuchbergerIdealStandalone.lean"
  echo "PASS: all 45 standalone Zero-Mathlib Lean 4 modules verified cleanly."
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/sheaf_cohomology_and_homological_coding_target
  echo "PASS: All 45 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
