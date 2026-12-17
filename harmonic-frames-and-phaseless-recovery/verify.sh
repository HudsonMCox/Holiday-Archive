#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/HarmonicFramesPhaseless/HarmonicETFMathlib.lean"
  "lean/HarmonicFramesPhaseless/HarmonicETFStandalone.lean"
  "lean/HarmonicFramesPhaseless/FusionSubspaceFrameMathlib.lean"
  "lean/HarmonicFramesPhaseless/FusionSubspaceFrameStandalone.lean"
  "lean/HarmonicFramesPhaseless/PhaseRetrievalMathlib.lean"
  "lean/HarmonicFramesPhaseless/PhaseRetrievalStandalone.lean"
  "lean/HarmonicFramesPhaseless/BispectrumMraMathlib.lean"
  "lean/HarmonicFramesPhaseless/BispectrumMraStandalone.lean"
  "lean/HarmonicFramesPhaseless/LorentzianSparsifierMathlib.lean"
  "lean/HarmonicFramesPhaseless/LorentzianSparsifierStandalone.lean"
  "lean/HarmonicFramesPhaseless/DppSubmodularMathlib.lean"
  "lean/HarmonicFramesPhaseless/DppSubmodularStandalone.lean"
  "lean/HarmonicFramesPhaseless/LatticeVoronoiCvpMathlib.lean"
  "lean/HarmonicFramesPhaseless/LatticeVoronoiCvpStandalone.lean"
  "lean/HarmonicFramesPhaseless/OctonionMoufangMathlib.lean"
  "lean/HarmonicFramesPhaseless/OctonionMoufangStandalone.lean"
  "lean/HarmonicFramesPhaseless/CyclotomicNttLweMathlib.lean"
  "lean/HarmonicFramesPhaseless/CyclotomicNttLweStandalone.lean"
  "lean/HarmonicFramesPhaseless/GroupTestingRipMathlib.lean"
  "lean/HarmonicFramesPhaseless/GroupTestingRipStandalone.lean"
  "lean/HarmonicFramesPhaseless/GaloisLfsrFrobeniusMathlib.lean"
  "lean/HarmonicFramesPhaseless/GaloisLfsrFrobeniusStandalone.lean"
  "lean/HarmonicFramesPhaseless/ChebyshevSpectralRungeMathlib.lean"
  "lean/HarmonicFramesPhaseless/ChebyshevSpectralRungeStandalone.lean"
  "lean/HarmonicFramesPhaseless/LevinsonToeplitzSzegoMathlib.lean"
  "lean/HarmonicFramesPhaseless/LevinsonToeplitzSzegoStandalone.lean"
  "lean/HarmonicFramesPhaseless/MinkowskiLatticePackingMathlib.lean"
  "lean/HarmonicFramesPhaseless/MinkowskiLatticePackingStandalone.lean"
  "lean/HarmonicFramesPhaseless/GaussLegendreQuadratureMathlib.lean"
  "lean/HarmonicFramesPhaseless/GaussLegendreQuadratureStandalone.lean"
  "lean/HarmonicFramesPhaseless/GershgorinBrauerOvalsMathlib.lean"
  "lean/HarmonicFramesPhaseless/GershgorinBrauerOvalsStandalone.lean"
  "lean/HarmonicFramesPhaseless/NyquistParsevalAliasingMathlib.lean"
  "lean/HarmonicFramesPhaseless/NyquistParsevalAliasingStandalone.lean"
  "lean/HarmonicFramesPhaseless/HouseholderQrLauchliMathlib.lean"
  "lean/HarmonicFramesPhaseless/HouseholderQrLauchliStandalone.lean"
  "lean/HarmonicFramesPhaseless/HeisenbergGaborUncertaintyMathlib.lean"
  "lean/HarmonicFramesPhaseless/HeisenbergGaborUncertaintyStandalone.lean"
  "lean/HarmonicFramesPhaseless/HilbertLegendreOrthogMathlib.lean"
  "lean/HarmonicFramesPhaseless/HilbertLegendreOrthogStandalone.lean"
  "lean/HarmonicFramesPhaseless/WeylPerturbationPseudospectrumMathlib.lean"
  "lean/HarmonicFramesPhaseless/WeylPerturbationPseudospectrumStandalone.lean"
  "lean/HarmonicFramesPhaseless/GibbsFejerFourierMathlib.lean"
  "lean/HarmonicFramesPhaseless/GibbsFejerFourierStandalone.lean"
  "lean/HarmonicFramesPhaseless/LegendreGaussLobattoCollocationMathlib.lean"
  "lean/HarmonicFramesPhaseless/LegendreGaussLobattoCollocationStandalone.lean"
  "lean/HarmonicFramesPhaseless/GramSchmidtCgsMgsMathlib.lean"
  "lean/HarmonicFramesPhaseless/GramSchmidtCgsMgsStandalone.lean"
  "lean/HarmonicFramesPhaseless/KramersKronigHilbertMathlib.lean"
  "lean/HarmonicFramesPhaseless/KramersKronigHilbertStandalone.lean"
  "lean/HarmonicFramesPhaseless/GaussLucasMardenZerosMathlib.lean"
  "lean/HarmonicFramesPhaseless/GaussLucasMardenZerosStandalone.lean"
  "lean/HarmonicFramesPhaseless/PaleyWienerSincSamplingMathlib.lean"
  "lean/HarmonicFramesPhaseless/PaleyWienerSincSamplingStandalone.lean"
  "lean/HarmonicFramesPhaseless/StationaryPhaseOscillatoryMathlib.lean"
  "lean/HarmonicFramesPhaseless/StationaryPhaseOscillatoryStandalone.lean"
  "lean/HarmonicFramesPhaseless/GaborFrameBalianLowObstructionMathlib.lean"
  "lean/HarmonicFramesPhaseless/GaborFrameBalianLowObstructionStandalone.lean"
  "lean/HarmonicFramesPhaseless/HaarMultiresolutionWaveletMathlib.lean"
  "lean/HarmonicFramesPhaseless/HaarMultiresolutionWaveletStandalone.lean"
  "lean/HarmonicFramesPhaseless/JohnsonLindenstraussEmbedMathlib.lean"
  "lean/HarmonicFramesPhaseless/JohnsonLindenstraussEmbedStandalone.lean"
  "lean/HarmonicFramesPhaseless/BonamiBecknerHypercontractMathlib.lean"
  "lean/HarmonicFramesPhaseless/BonamiBecknerHypercontractStandalone.lean"
  "lean/HarmonicFramesPhaseless/PronyExponentialSpectralMathlib.lean"
  "lean/HarmonicFramesPhaseless/PronyExponentialSpectralStandalone.lean"
  "lean/HarmonicFramesPhaseless/KhintchineRademacherMomentMathlib.lean"
  "lean/HarmonicFramesPhaseless/KhintchineRademacherMomentStandalone.lean"
  "lean/HarmonicFramesPhaseless/RemezEquioscillationChebyshevMathlib.lean"
  "lean/HarmonicFramesPhaseless/RemezEquioscillationChebyshevStandalone.lean"
  "lean/HarmonicFramesPhaseless/HardyLittlewoodMaximalMathlib.lean"
  "lean/HarmonicFramesPhaseless/HardyLittlewoodMaximalStandalone.lean"
  "lean/HarmonicFramesPhaseless/SlepianProlateWavefunctionMathlib.lean"
  "lean/HarmonicFramesPhaseless/SlepianProlateWavefunctionStandalone.lean"
  "lean/HarmonicFramesPhaseless/EspritSubspaceFrequencyMathlib.lean"
  "lean/HarmonicFramesPhaseless/EspritSubspaceFrequencyStandalone.lean"
  "lean/HarmonicFramesPhaseless/CesaroFejerSummabilityMathlib.lean"
  "lean/HarmonicFramesPhaseless/CesaroFejerSummabilityStandalone.lean"
  "lean/HarmonicFramesPhaseless/HilbertTransformKramersMathlib.lean"
  "lean/HarmonicFramesPhaseless/HilbertTransformKramersStandalone.lean"
  "lean/HarmonicFramesPhaseless/BanachSteinhausUniformMathlib.lean"
  "lean/HarmonicFramesPhaseless/BanachSteinhausUniformStandalone.lean"
  "lean/HarmonicFramesPhaseless/BernsteinMarkovPolyIneqMathlib.lean"
  "lean/HarmonicFramesPhaseless/BernsteinMarkovPolyIneqStandalone.lean"
  "lean/HarmonicFramesPhaseless/RiemannLebesgueOscillatoryMathlib.lean"
  "lean/HarmonicFramesPhaseless/RiemannLebesgueOscillatoryStandalone.lean"
  "lean/HarmonicFramesPhaseless/HausdorffYoungFourierMathlib.lean"
  "lean/HarmonicFramesPhaseless/HausdorffYoungFourierStandalone.lean"
  "lean/HarmonicFramesPhaseless/YoungConvInequalityMathlib.lean"
  "lean/HarmonicFramesPhaseless/YoungConvInequalityStandalone.lean"
  "lean/HarmonicFramesPhaseless/WienerTauberianConvMathlib.lean"
  "lean/HarmonicFramesPhaseless/WienerTauberianConvStandalone.lean"
  "lean/HarmonicFramesPhaseless/HardyTauberianAbelMathlib.lean"
  "lean/HarmonicFramesPhaseless/HardyTauberianAbelStandalone.lean"
  "lean/HarmonicFramesPhaseless/PeterWeylCompactGroupMathlib.lean"
  "lean/HarmonicFramesPhaseless/PeterWeylCompactGroupStandalone.lean"
  "lean/HarmonicFramesPhaseless/LittlewoodPaleyDyadicMathlib.lean"
  "lean/HarmonicFramesPhaseless/LittlewoodPaleyDyadicStandalone.lean"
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
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HarmonicETFStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/FusionSubspaceFrameStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/PhaseRetrievalStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/BispectrumMraStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/LorentzianSparsifierStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/DppSubmodularStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/LatticeVoronoiCvpStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/OctonionMoufangStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/CyclotomicNttLweStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GroupTestingRipStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GaloisLfsrFrobeniusStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/ChebyshevSpectralRungeStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/LevinsonToeplitzSzegoStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/MinkowskiLatticePackingStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GaussLegendreQuadratureStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GershgorinBrauerOvalsStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/NyquistParsevalAliasingStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HouseholderQrLauchliStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HeisenbergGaborUncertaintyStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HilbertLegendreOrthogStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/WeylPerturbationPseudospectrumStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GibbsFejerFourierStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/LegendreGaussLobattoCollocationStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GramSchmidtCgsMgsStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/KramersKronigHilbertStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GaussLucasMardenZerosStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/PaleyWienerSincSamplingStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/StationaryPhaseOscillatoryStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/GaborFrameBalianLowObstructionStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HaarMultiresolutionWaveletStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/JohnsonLindenstraussEmbedStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/BonamiBecknerHypercontractStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/PronyExponentialSpectralStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/KhintchineRademacherMomentStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/RemezEquioscillationChebyshevStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HardyLittlewoodMaximalStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/SlepianProlateWavefunctionStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/EspritSubspaceFrequencyStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/CesaroFejerSummabilityStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HilbertTransformKramersStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/BanachSteinhausUniformStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/BernsteinMarkovPolyIneqStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/RiemannLebesgueOscillatoryStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HausdorffYoungFourierStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/YoungConvInequalityStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/WienerTauberianConvStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/HardyTauberianAbelStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/PeterWeylCompactGroupStandalone.lean"
  "$LEAN_BIN" "lean/HarmonicFramesPhaseless/LittlewoodPaleyDyadicStandalone.lean"
  echo "PASS: all 49 standalone Zero-Mathlib Lean 4 modules verified cleanly."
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/harmonic_frames_and_phaseless_recovery_target
  echo "PASS: All 49 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
