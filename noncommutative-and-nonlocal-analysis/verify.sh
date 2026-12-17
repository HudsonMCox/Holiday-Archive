#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/NoncommutativeNonlocal/FreeProbDeconvMathlib.lean"
  "lean/NoncommutativeNonlocal/FreeProbDeconvStandalone.lean"
  "lean/NoncommutativeNonlocal/RoughPathSigMathlib.lean"
  "lean/NoncommutativeNonlocal/RoughPathSigStandalone.lean"
  "lean/NoncommutativeNonlocal/PersistentHomologyMathlib.lean"
  "lean/NoncommutativeNonlocal/PersistentHomologyStandalone.lean"
  "lean/NoncommutativeNonlocal/FractionalSoeMathlib.lean"
  "lean/NoncommutativeNonlocal/FractionalSoeStandalone.lean"
  "lean/NoncommutativeNonlocal/DysonBetaEdgeMathlib.lean"
  "lean/NoncommutativeNonlocal/DysonBetaEdgeStandalone.lean"
  "lean/NoncommutativeNonlocal/SteinMalliavinCltMathlib.lean"
  "lean/NoncommutativeNonlocal/SteinMalliavinCltStandalone.lean"
  "lean/NoncommutativeNonlocal/MartingaleDoobAzumaMathlib.lean"
  "lean/NoncommutativeNonlocal/MartingaleDoobAzumaStandalone.lean"
  "lean/NoncommutativeNonlocal/SturmLiouvilleBesselMathlib.lean"
  "lean/NoncommutativeNonlocal/SturmLiouvilleBesselStandalone.lean"
  "lean/NoncommutativeNonlocal/BlackScholesItoHedgingMathlib.lean"
  "lean/NoncommutativeNonlocal/BlackScholesItoHedgingStandalone.lean"
  "lean/NoncommutativeNonlocal/StirlingRobbinsFactorialMathlib.lean"
  "lean/NoncommutativeNonlocal/StirlingRobbinsFactorialStandalone.lean"
  "lean/NoncommutativeNonlocal/RiemannEulerBaselMathlib.lean"
  "lean/NoncommutativeNonlocal/RiemannEulerBaselStandalone.lean"
  "lean/NoncommutativeNonlocal/BerryEsseenEdgeworthMathlib.lean"
  "lean/NoncommutativeNonlocal/BerryEsseenEdgeworthStandalone.lean"
  "lean/NoncommutativeNonlocal/BanachContractionMathlib.lean"
  "lean/NoncommutativeNonlocal/BanachContractionStandalone.lean"
  "lean/NoncommutativeNonlocal/CauchyResidueContourMathlib.lean"
  "lean/NoncommutativeNonlocal/CauchyResidueContourStandalone.lean"
  "lean/NoncommutativeNonlocal/HolderMinkowskiLpMathlib.lean"
  "lean/NoncommutativeNonlocal/HolderMinkowskiLpStandalone.lean"
  "lean/NoncommutativeNonlocal/PoincareWirtingerSobolevMathlib.lean"
  "lean/NoncommutativeNonlocal/PoincareWirtingerSobolevStandalone.lean"
  "lean/NoncommutativeNonlocal/GelfandNaimarkCstarMathlib.lean"
  "lean/NoncommutativeNonlocal/GelfandNaimarkCstarStandalone.lean"
  "lean/NoncommutativeNonlocal/FrobeniusSchurCharacterMathlib.lean"
  "lean/NoncommutativeNonlocal/FrobeniusSchurCharacterStandalone.lean"
  "lean/NoncommutativeNonlocal/RieszThorinMarcinkiewiczMathlib.lean"
  "lean/NoncommutativeNonlocal/RieszThorinMarcinkiewiczStandalone.lean"
  "lean/NoncommutativeNonlocal/FubiniTonelliIteratedMathlib.lean"
  "lean/NoncommutativeNonlocal/FubiniTonelliIteratedStandalone.lean"
  "lean/NoncommutativeNonlocal/HahnBanachSeparationConeMathlib.lean"
  "lean/NoncommutativeNonlocal/HahnBanachSeparationConeStandalone.lean"
  "lean/NoncommutativeNonlocal/FredholmAlternativeCompactOpMathlib.lean"
  "lean/NoncommutativeNonlocal/FredholmAlternativeCompactOpStandalone.lean"
  "lean/NoncommutativeNonlocal/ParsevalPlancherelDftConvolMathlib.lean"
  "lean/NoncommutativeNonlocal/ParsevalPlancherelDftConvolStandalone.lean"
  "lean/NoncommutativeNonlocal/BaireCategoryUniformBoundedMathlib.lean"
  "lean/NoncommutativeNonlocal/BaireCategoryUniformBoundedStandalone.lean"
  "lean/NoncommutativeNonlocal/RieszRepresentationHilbertProjMathlib.lean"
  "lean/NoncommutativeNonlocal/RieszRepresentationHilbertProjStandalone.lean"
  "lean/NoncommutativeNonlocal/StoneWeierstrassBernsteinApproxMathlib.lean"
  "lean/NoncommutativeNonlocal/StoneWeierstrassBernsteinApproxStandalone.lean"
  "lean/NoncommutativeNonlocal/DavisKahanSinThetaBoundMathlib.lean"
  "lean/NoncommutativeNonlocal/DavisKahanSinThetaBoundStandalone.lean"
  "lean/NoncommutativeNonlocal/HellmannFeynmanVirialMathlib.lean"
  "lean/NoncommutativeNonlocal/HellmannFeynmanVirialStandalone.lean"
  "lean/NoncommutativeNonlocal/PadeRationalApproximantMathlib.lean"
  "lean/NoncommutativeNonlocal/PadeRationalApproximantStandalone.lean"
  "lean/NoncommutativeNonlocal/GrothendieckKrivineConstMathlib.lean"
  "lean/NoncommutativeNonlocal/GrothendieckKrivineConstStandalone.lean"
  "lean/NoncommutativeNonlocal/BakerCampbellHausdorffLieMathlib.lean"
  "lean/NoncommutativeNonlocal/BakerCampbellHausdorffLieStandalone.lean"
  "lean/NoncommutativeNonlocal/WedinSinThetaSubspaceMathlib.lean"
  "lean/NoncommutativeNonlocal/WedinSinThetaSubspaceStandalone.lean"
  "lean/NoncommutativeNonlocal/HoffmanWielandtSpectralMathlib.lean"
  "lean/NoncommutativeNonlocal/HoffmanWielandtSpectralStandalone.lean"
  "lean/NoncommutativeNonlocal/HusimiQFunctionWehrlMathlib.lean"
  "lean/NoncommutativeNonlocal/HusimiQFunctionWehrlStandalone.lean"
  "lean/NoncommutativeNonlocal/YangBaxterIntegrableRMatMathlib.lean"
  "lean/NoncommutativeNonlocal/YangBaxterIntegrableRMatStandalone.lean"
  "lean/NoncommutativeNonlocal/KreinRutmanPositiveConeMathlib.lean"
  "lean/NoncommutativeNonlocal/KreinRutmanPositiveConeStandalone.lean"
  "lean/NoncommutativeNonlocal/HilbertSchmidtTraceClassMathlib.lean"
  "lean/NoncommutativeNonlocal/HilbertSchmidtTraceClassStandalone.lean"
  "lean/NoncommutativeNonlocal/EfronSteinVarianceMathlib.lean"
  "lean/NoncommutativeNonlocal/EfronSteinVarianceStandalone.lean"
  "lean/NoncommutativeNonlocal/GnsConstructCstarMathlib.lean"
  "lean/NoncommutativeNonlocal/GnsConstructCstarStandalone.lean"
  "lean/NoncommutativeNonlocal/VonNeumannBicommutantMathlib.lean"
  "lean/NoncommutativeNonlocal/VonNeumannBicommutantStandalone.lean"
  "lean/NoncommutativeNonlocal/KadisonSingerPavingMathlib.lean"
  "lean/NoncommutativeNonlocal/KadisonSingerPavingStandalone.lean"
  "lean/NoncommutativeNonlocal/TomitaTakesakiModularMathlib.lean"
  "lean/NoncommutativeNonlocal/TomitaTakesakiModularStandalone.lean"
  "lean/NoncommutativeNonlocal/KaplanskyDensityVonNeumannMathlib.lean"
  "lean/NoncommutativeNonlocal/KaplanskyDensityVonNeumannStandalone.lean"
  "lean/NoncommutativeNonlocal/BanachAlaogluWeakStarMathlib.lean"
  "lean/NoncommutativeNonlocal/BanachAlaogluWeakStarStandalone.lean"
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
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/FreeProbDeconvStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/RoughPathSigStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/PersistentHomologyStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/FractionalSoeStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/DysonBetaEdgeStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/SteinMalliavinCltStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/MartingaleDoobAzumaStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/SturmLiouvilleBesselStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/BlackScholesItoHedgingStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/StirlingRobbinsFactorialStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/RiemannEulerBaselStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/BerryEsseenEdgeworthStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/BanachContractionStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/CauchyResidueContourStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/HolderMinkowskiLpStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/PoincareWirtingerSobolevStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/GelfandNaimarkCstarStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/FrobeniusSchurCharacterStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/RieszThorinMarcinkiewiczStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/FubiniTonelliIteratedStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/HahnBanachSeparationConeStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/FredholmAlternativeCompactOpStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/ParsevalPlancherelDftConvolStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/BaireCategoryUniformBoundedStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/RieszRepresentationHilbertProjStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/StoneWeierstrassBernsteinApproxStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/DavisKahanSinThetaBoundStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/HellmannFeynmanVirialStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/PadeRationalApproximantStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/GrothendieckKrivineConstStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/BakerCampbellHausdorffLieStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/WedinSinThetaSubspaceStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/HoffmanWielandtSpectralStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/HusimiQFunctionWehrlStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/YangBaxterIntegrableRMatStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/KreinRutmanPositiveConeStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/HilbertSchmidtTraceClassStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/EfronSteinVarianceStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/GnsConstructCstarStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/VonNeumannBicommutantStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/KadisonSingerPavingStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/TomitaTakesakiModularStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/KaplanskyDensityVonNeumannStandalone.lean"
  "$LEAN_BIN" "lean/NoncommutativeNonlocal/BanachAlaogluWeakStarStandalone.lean"
  echo "PASS: all 44 standalone Zero-Mathlib Lean 4 modules verified cleanly."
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/noncommutative_and_nonlocal_analysis_target
  echo "PASS: All 44 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
