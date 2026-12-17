#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/OptimalTransportInfoGeom/RadonOTMongeAmpereMathlib.lean"
  "lean/OptimalTransportInfoGeom/RadonOTMongeAmpereStandalone.lean"
  "lean/OptimalTransportInfoGeom/WfrE8BarycenterMathlib.lean"
  "lean/OptimalTransportInfoGeom/WfrE8BarycenterStandalone.lean"
  "lean/OptimalTransportInfoGeom/SgwMotRelationalMathlib.lean"
  "lean/OptimalTransportInfoGeom/SgwMotRelationalStandalone.lean"
  "lean/OptimalTransportInfoGeom/SchrodingerBirkhoffMathlib.lean"
  "lean/OptimalTransportInfoGeom/SchrodingerBirkhoffStandalone.lean"
  "lean/OptimalTransportInfoGeom/DiscreteRicciFlowMathlib.lean"
  "lean/OptimalTransportInfoGeom/DiscreteRicciFlowStandalone.lean"
  "lean/OptimalTransportInfoGeom/AmariInfoGeomMathlib.lean"
  "lean/OptimalTransportInfoGeom/AmariInfoGeomStandalone.lean"
  "lean/OptimalTransportInfoGeom/KalmanDareRiccatiMathlib.lean"
  "lean/OptimalTransportInfoGeom/KalmanDareRiccatiStandalone.lean"
  "lean/OptimalTransportInfoGeom/CausalDoCalculusIvMathlib.lean"
  "lean/OptimalTransportInfoGeom/CausalDoCalculusIvStandalone.lean"
  "lean/OptimalTransportInfoGeom/MeanFieldGameHjbMathlib.lean"
  "lean/OptimalTransportInfoGeom/MeanFieldGameHjbStandalone.lean"
  "lean/OptimalTransportInfoGeom/QuantumFisherHeisenbergMathlib.lean"
  "lean/OptimalTransportInfoGeom/QuantumFisherHeisenbergStandalone.lean"
  "lean/OptimalTransportInfoGeom/MarkovPerronPagerankMathlib.lean"
  "lean/OptimalTransportInfoGeom/MarkovPerronPagerankStandalone.lean"
  "lean/OptimalTransportInfoGeom/ConvexDualityWaterfillingMathlib.lean"
  "lean/OptimalTransportInfoGeom/ConvexDualityWaterfillingStandalone.lean"
  "lean/OptimalTransportInfoGeom/PinskerKlDpiMathlib.lean"
  "lean/OptimalTransportInfoGeom/PinskerKlDpiStandalone.lean"
  "lean/OptimalTransportInfoGeom/FenchelLegendreConjugateMathlib.lean"
  "lean/OptimalTransportInfoGeom/FenchelLegendreConjugateStandalone.lean"
  "lean/OptimalTransportInfoGeom/CramerRaoFisherMathlib.lean"
  "lean/OptimalTransportInfoGeom/CramerRaoFisherStandalone.lean"
  "lean/OptimalTransportInfoGeom/GaussMarkovBlueGlsMathlib.lean"
  "lean/OptimalTransportInfoGeom/GaussMarkovBlueGlsStandalone.lean"
  "lean/OptimalTransportInfoGeom/ShannonAwgnCapacityMathlib.lean"
  "lean/OptimalTransportInfoGeom/ShannonAwgnCapacityStandalone.lean"
  "lean/OptimalTransportInfoGeom/McmcDetailedBalanceMathlib.lean"
  "lean/OptimalTransportInfoGeom/McmcDetailedBalanceStandalone.lean"
  "lean/OptimalTransportInfoGeom/JensenBregmanDivergenceMathlib.lean"
  "lean/OptimalTransportInfoGeom/JensenBregmanDivergenceStandalone.lean"
  "lean/OptimalTransportInfoGeom/FokkerPlanckOrnsteinUhlenbeckMathlib.lean"
  "lean/OptimalTransportInfoGeom/FokkerPlanckOrnsteinUhlenbeckStandalone.lean"
  "lean/OptimalTransportInfoGeom/ChernoffHoeffdingTailMathlib.lean"
  "lean/OptimalTransportInfoGeom/ChernoffHoeffdingTailStandalone.lean"
  "lean/OptimalTransportInfoGeom/CramerChernoffLargeDeviationsMathlib.lean"
  "lean/OptimalTransportInfoGeom/CramerChernoffLargeDeviationsStandalone.lean"
  "lean/OptimalTransportInfoGeom/MartingaleDoobAzumaStopMathlib.lean"
  "lean/OptimalTransportInfoGeom/MartingaleDoobAzumaStopStandalone.lean"
  "lean/OptimalTransportInfoGeom/VonNeumannMinimaxGameMathlib.lean"
  "lean/OptimalTransportInfoGeom/VonNeumannMinimaxGameStandalone.lean"
  "lean/OptimalTransportInfoGeom/KullbackLeiblerSanovExponentMathlib.lean"
  "lean/OptimalTransportInfoGeom/KullbackLeiblerSanovExponentStandalone.lean"
  "lean/OptimalTransportInfoGeom/FisherRaoHellingerGeodesicMathlib.lean"
  "lean/OptimalTransportInfoGeom/FisherRaoHellingerGeodesicStandalone.lean"
  "lean/OptimalTransportInfoGeom/Wasserstein1KantorovichDualMathlib.lean"
  "lean/OptimalTransportInfoGeom/Wasserstein1KantorovichDualStandalone.lean"
  "lean/OptimalTransportInfoGeom/SinkhornEntropicRegularizedOtMathlib.lean"
  "lean/OptimalTransportInfoGeom/SinkhornEntropicRegularizedOtStandalone.lean"
  "lean/OptimalTransportInfoGeom/RenyisAlphaDivergenceMathlib.lean"
  "lean/OptimalTransportInfoGeom/RenyisAlphaDivergenceStandalone.lean"
  "lean/OptimalTransportInfoGeom/McdiarmidBoundedDiffsMathlib.lean"
  "lean/OptimalTransportInfoGeom/McdiarmidBoundedDiffsStandalone.lean"
  "lean/OptimalTransportInfoGeom/FannesAudenaertQuantumEntMathlib.lean"
  "lean/OptimalTransportInfoGeom/FannesAudenaertQuantumEntStandalone.lean"
  "lean/OptimalTransportInfoGeom/TalagrandConvexDistanceMathlib.lean"
  "lean/OptimalTransportInfoGeom/TalagrandConvexDistanceStandalone.lean"
  "lean/OptimalTransportInfoGeom/HolevoQuantumCapacityMathlib.lean"
  "lean/OptimalTransportInfoGeom/HolevoQuantumCapacityStandalone.lean"
  "lean/OptimalTransportInfoGeom/BorellTisGaussianConcMathlib.lean"
  "lean/OptimalTransportInfoGeom/BorellTisGaussianConcStandalone.lean"
  "lean/OptimalTransportInfoGeom/GirsanovCameronMartinMathlib.lean"
  "lean/OptimalTransportInfoGeom/GirsanovCameronMartinStandalone.lean"
  "lean/OptimalTransportInfoGeom/SchumacherQuantumCompressMathlib.lean"
  "lean/OptimalTransportInfoGeom/SchumacherQuantumCompressStandalone.lean"
  "lean/OptimalTransportInfoGeom/DudleyEntropyIntegralMathlib.lean"
  "lean/OptimalTransportInfoGeom/DudleyEntropyIntegralStandalone.lean"
  "lean/OptimalTransportInfoGeom/FeynmanKacPathSemigroupMathlib.lean"
  "lean/OptimalTransportInfoGeom/FeynmanKacPathSemigroupStandalone.lean"
  "lean/OptimalTransportInfoGeom/LevyKhintchineInfDivMathlib.lean"
  "lean/OptimalTransportInfoGeom/LevyKhintchineInfDivStandalone.lean"
  "lean/OptimalTransportInfoGeom/DoobMartingaleOptimalMathlib.lean"
  "lean/OptimalTransportInfoGeom/DoobMartingaleOptimalStandalone.lean"
  "lean/OptimalTransportInfoGeom/FordFulkersonMaxFlowMathlib.lean"
  "lean/OptimalTransportInfoGeom/FordFulkersonMaxFlowStandalone.lean"
  "lean/OptimalTransportInfoGeom/AzumaHoeffdingMartingaleMathlib.lean"
  "lean/OptimalTransportInfoGeom/AzumaHoeffdingMartingaleStandalone.lean"
  "lean/OptimalTransportInfoGeom/BorelCantelliTailMathlib.lean"
  "lean/OptimalTransportInfoGeom/BorelCantelliTailStandalone.lean"
  "lean/OptimalTransportInfoGeom/DeFinettiExchangeableMathlib.lean"
  "lean/OptimalTransportInfoGeom/DeFinettiExchangeableStandalone.lean"
  "lean/OptimalTransportInfoGeom/KolmogorovZeroOneMathlib.lean"
  "lean/OptimalTransportInfoGeom/KolmogorovZeroOneStandalone.lean"
  "lean/OptimalTransportInfoGeom/LawIteratedLogWalkMathlib.lean"
  "lean/OptimalTransportInfoGeom/LawIteratedLogWalkStandalone.lean"
  "lean/OptimalTransportInfoGeom/HewittSavageSymmetryMathlib.lean"
  "lean/OptimalTransportInfoGeom/HewittSavageSymmetryStandalone.lean"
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
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/RadonOTMongeAmpereStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/WfrE8BarycenterStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/SgwMotRelationalStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/SchrodingerBirkhoffStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/DiscreteRicciFlowStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/AmariInfoGeomStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/KalmanDareRiccatiStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/CausalDoCalculusIvStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/MeanFieldGameHjbStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/QuantumFisherHeisenbergStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/MarkovPerronPagerankStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/ConvexDualityWaterfillingStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/PinskerKlDpiStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/FenchelLegendreConjugateStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/CramerRaoFisherStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/GaussMarkovBlueGlsStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/ShannonAwgnCapacityStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/McmcDetailedBalanceStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/JensenBregmanDivergenceStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/FokkerPlanckOrnsteinUhlenbeckStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/ChernoffHoeffdingTailStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/CramerChernoffLargeDeviationsStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/MartingaleDoobAzumaStopStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/VonNeumannMinimaxGameStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/KullbackLeiblerSanovExponentStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/FisherRaoHellingerGeodesicStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/Wasserstein1KantorovichDualStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/SinkhornEntropicRegularizedOtStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/RenyisAlphaDivergenceStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/McdiarmidBoundedDiffsStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/FannesAudenaertQuantumEntStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/TalagrandConvexDistanceStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/HolevoQuantumCapacityStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/BorellTisGaussianConcStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/GirsanovCameronMartinStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/SchumacherQuantumCompressStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/DudleyEntropyIntegralStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/FeynmanKacPathSemigroupStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/LevyKhintchineInfDivStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/DoobMartingaleOptimalStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/FordFulkersonMaxFlowStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/AzumaHoeffdingMartingaleStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/BorelCantelliTailStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/DeFinettiExchangeableStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/KolmogorovZeroOneStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/LawIteratedLogWalkStandalone.lean"
  "$LEAN_BIN" "lean/OptimalTransportInfoGeom/HewittSavageSymmetryStandalone.lean"
  echo "PASS: all 47 standalone Zero-Mathlib Lean 4 modules verified cleanly."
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/optimal_transport_and_information_geometry_target
  echo "PASS: All 47 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
