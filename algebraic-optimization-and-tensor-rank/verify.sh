#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/AlgebraicOptTensorRank/ChordalLasserreMathlib.lean"
  "lean/AlgebraicOptTensorRank/ChordalLasserreStandalone.lean"
  "lean/AlgebraicOptTensorRank/TensorBorderRankMathlib.lean"
  "lean/AlgebraicOptTensorRank/TensorBorderRankStandalone.lean"
  "lean/AlgebraicOptTensorRank/TropicalNewtonReluMathlib.lean"
  "lean/AlgebraicOptTensorRank/TropicalNewtonReluStandalone.lean"
  "lean/AlgebraicOptTensorRank/IsoTns2DMathlib.lean"
  "lean/AlgebraicOptTensorRank/IsoTns2DStandalone.lean"
  "lean/AlgebraicOptTensorRank/RiemannianMatCompMathlib.lean"
  "lean/AlgebraicOptTensorRank/RiemannianMatCompStandalone.lean"
  "lean/AlgebraicOptTensorRank/MinPlusNetCalcMathlib.lean"
  "lean/AlgebraicOptTensorRank/MinPlusNetCalcStandalone.lean"
  "lean/AlgebraicOptTensorRank/MeraScaleNetMathlib.lean"
  "lean/AlgebraicOptTensorRank/MeraScaleNetStandalone.lean"
  "lean/AlgebraicOptTensorRank/SubmodularLovaszMathlib.lean"
  "lean/AlgebraicOptTensorRank/SubmodularLovaszStandalone.lean"
  "lean/AlgebraicOptTensorRank/StiefelGrassmannMathlib.lean"
  "lean/AlgebraicOptTensorRank/StiefelGrassmannStandalone.lean"
  "lean/AlgebraicOptTensorRank/OptimisticMirrorGameMathlib.lean"
  "lean/AlgebraicOptTensorRank/OptimisticMirrorGameStandalone.lean"
  "lean/AlgebraicOptTensorRank/PositroidPluckerClusterMathlib.lean"
  "lean/AlgebraicOptTensorRank/PositroidPluckerClusterStandalone.lean"
  "lean/AlgebraicOptTensorRank/BirkhoffPermanentVdwMathlib.lean"
  "lean/AlgebraicOptTensorRank/BirkhoffPermanentVdwStandalone.lean"
  "lean/AlgebraicOptTensorRank/KnapsackBellmanFptasMathlib.lean"
  "lean/AlgebraicOptTensorRank/KnapsackBellmanFptasStandalone.lean"
  "lean/AlgebraicOptTensorRank/TutteChromaticPlanarMathlib.lean"
  "lean/AlgebraicOptTensorRank/TutteChromaticPlanarStandalone.lean"
  "lean/AlgebraicOptTensorRank/CatalanDyckMotzkinMathlib.lean"
  "lean/AlgebraicOptTensorRank/CatalanDyckMotzkinStandalone.lean"
  "lean/AlgebraicOptTensorRank/RamseyTuranExtremalMathlib.lean"
  "lean/AlgebraicOptTensorRank/RamseyTuranExtremalStandalone.lean"
  "lean/AlgebraicOptTensorRank/MaxFlowMinCutDualityMathlib.lean"
  "lean/AlgebraicOptTensorRank/MaxFlowMinCutDualityStandalone.lean"
  "lean/AlgebraicOptTensorRank/HallKonigBipartiteMathlib.lean"
  "lean/AlgebraicOptTensorRank/HallKonigBipartiteStandalone.lean"
  "lean/AlgebraicOptTensorRank/SpernerBrouwerFixedPointMathlib.lean"
  "lean/AlgebraicOptTensorRank/SpernerBrouwerFixedPointStandalone.lean"
  "lean/AlgebraicOptTensorRank/CayleyHamiltonJordanMathlib.lean"
  "lean/AlgebraicOptTensorRank/CayleyHamiltonJordanStandalone.lean"
  "lean/AlgebraicOptTensorRank/PerronCollatzWielandtMathlib.lean"
  "lean/AlgebraicOptTensorRank/PerronCollatzWielandtStandalone.lean"
  "lean/AlgebraicOptTensorRank/SchurComplementInertiaMathlib.lean"
  "lean/AlgebraicOptTensorRank/SchurComplementInertiaStandalone.lean"
  "lean/AlgebraicOptTensorRank/CourantFischerInterlacingMathlib.lean"
  "lean/AlgebraicOptTensorRank/CourantFischerInterlacingStandalone.lean"
  "lean/AlgebraicOptTensorRank/SylvesterLyapunovStabilityMathlib.lean"
  "lean/AlgebraicOptTensorRank/SylvesterLyapunovStabilityStandalone.lean"
  "lean/AlgebraicOptTensorRank/CholeskyLdlInertiaMathlib.lean"
  "lean/AlgebraicOptTensorRank/CholeskyLdlInertiaStandalone.lean"
  "lean/AlgebraicOptTensorRank/BellmanOptimalControlLqrMathlib.lean"
  "lean/AlgebraicOptTensorRank/BellmanOptimalControlLqrStandalone.lean"
  "lean/AlgebraicOptTensorRank/SvdEckartYoungLowRankMathlib.lean"
  "lean/AlgebraicOptTensorRank/SvdEckartYoungLowRankStandalone.lean"
  "lean/AlgebraicOptTensorRank/KarushKuhnTuckerQpMathlib.lean"
  "lean/AlgebraicOptTensorRank/KarushKuhnTuckerQpStandalone.lean"
  "lean/AlgebraicOptTensorRank/LegendreFenchelMoreauEnvelopeMathlib.lean"
  "lean/AlgebraicOptTensorRank/LegendreFenchelMoreauEnvelopeStandalone.lean"
  "lean/AlgebraicOptTensorRank/KreinMilmanExtremePointsMathlib.lean"
  "lean/AlgebraicOptTensorRank/KreinMilmanExtremePointsStandalone.lean"
  "lean/AlgebraicOptTensorRank/HadamardFischerDetBoundMathlib.lean"
  "lean/AlgebraicOptTensorRank/HadamardFischerDetBoundStandalone.lean"
  "lean/AlgebraicOptTensorRank/MarchenkoPasturRandomMatrixMathlib.lean"
  "lean/AlgebraicOptTensorRank/MarchenkoPasturRandomMatrixStandalone.lean"
  "lean/AlgebraicOptTensorRank/GershgorinBauerFikeSpecMathlib.lean"
  "lean/AlgebraicOptTensorRank/GershgorinBauerFikeSpecStandalone.lean"
  "lean/AlgebraicOptTensorRank/SemicircleFreeConvolutionMathlib.lean"
  "lean/AlgebraicOptTensorRank/SemicircleFreeConvolutionStandalone.lean"
  "lean/AlgebraicOptTensorRank/LanczosKrylovTridiagMathlib.lean"
  "lean/AlgebraicOptTensorRank/LanczosKrylovTridiagStandalone.lean"
  "lean/AlgebraicOptTensorRank/GinibreCircularLawMatrixMathlib.lean"
  "lean/AlgebraicOptTensorRank/GinibreCircularLawMatrixStandalone.lean"
  "lean/AlgebraicOptTensorRank/GordonMinmaxGaussianMathlib.lean"
  "lean/AlgebraicOptTensorRank/GordonMinmaxGaussianStandalone.lean"
  "lean/AlgebraicOptTensorRank/HallMarriageBipartiteMathlib.lean"
  "lean/AlgebraicOptTensorRank/HallMarriageBipartiteStandalone.lean"
  "lean/AlgebraicOptTensorRank/SchauderBrouwerFixedPtMathlib.lean"
  "lean/AlgebraicOptTensorRank/SchauderBrouwerFixedPtStandalone.lean"
  "lean/AlgebraicOptTensorRank/SauerShelahVcDimMathlib.lean"
  "lean/AlgebraicOptTensorRank/SauerShelahVcDimStandalone.lean"
  "lean/AlgebraicOptTensorRank/TuttePolyChromaticMathlib.lean"
  "lean/AlgebraicOptTensorRank/TuttePolyChromaticStandalone.lean"
  "lean/AlgebraicOptTensorRank/PolyaBurnsideEnumMathlib.lean"
  "lean/AlgebraicOptTensorRank/PolyaBurnsideEnumStandalone.lean"
  "lean/AlgebraicOptTensorRank/SchurColoringSumMathlib.lean"
  "lean/AlgebraicOptTensorRank/SchurColoringSumStandalone.lean"
  "lean/AlgebraicOptTensorRank/KruskalMatroidGreedyMathlib.lean"
  "lean/AlgebraicOptTensorRank/KruskalMatroidGreedyStandalone.lean"
  "lean/AlgebraicOptTensorRank/MengerVertexConnectivityMathlib.lean"
  "lean/AlgebraicOptTensorRank/MengerVertexConnectivityStandalone.lean"
  "lean/AlgebraicOptTensorRank/TuttePerfectMatchingMathlib.lean"
  "lean/AlgebraicOptTensorRank/TuttePerfectMatchingStandalone.lean"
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
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/ChordalLasserreStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/TensorBorderRankStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/TropicalNewtonReluStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/IsoTns2DStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/RiemannianMatCompStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/MinPlusNetCalcStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/MeraScaleNetStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SubmodularLovaszStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/StiefelGrassmannStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/OptimisticMirrorGameStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/PositroidPluckerClusterStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/BirkhoffPermanentVdwStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/KnapsackBellmanFptasStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/TutteChromaticPlanarStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/CatalanDyckMotzkinStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/RamseyTuranExtremalStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/MaxFlowMinCutDualityStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/HallKonigBipartiteStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SpernerBrouwerFixedPointStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/CayleyHamiltonJordanStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/PerronCollatzWielandtStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SchurComplementInertiaStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/CourantFischerInterlacingStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SylvesterLyapunovStabilityStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/CholeskyLdlInertiaStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/BellmanOptimalControlLqrStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SvdEckartYoungLowRankStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/KarushKuhnTuckerQpStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/LegendreFenchelMoreauEnvelopeStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/KreinMilmanExtremePointsStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/HadamardFischerDetBoundStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/MarchenkoPasturRandomMatrixStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/GershgorinBauerFikeSpecStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SemicircleFreeConvolutionStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/LanczosKrylovTridiagStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/GinibreCircularLawMatrixStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/GordonMinmaxGaussianStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/HallMarriageBipartiteStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SchauderBrouwerFixedPtStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SauerShelahVcDimStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/TuttePolyChromaticStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/PolyaBurnsideEnumStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/SchurColoringSumStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/KruskalMatroidGreedyStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/MengerVertexConnectivityStandalone.lean"
  "$LEAN_BIN" "lean/AlgebraicOptTensorRank/TuttePerfectMatchingStandalone.lean"
  echo "PASS: all 46 standalone Zero-Mathlib Lean 4 modules verified cleanly."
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/algebraic_optimization_and_tensor_rank_target
  echo "PASS: All 46 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
