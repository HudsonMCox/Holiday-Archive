#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/TopologicalNoneqPhysics/TopologicalPhotonicsMathlib.lean"
  "lean/TopologicalNoneqPhysics/TopologicalPhotonicsStandalone.lean"
  "lean/TopologicalNoneqPhysics/IntegrableLaxTodaMathlib.lean"
  "lean/TopologicalNoneqPhysics/IntegrableLaxTodaStandalone.lean"
  "lean/TopologicalNoneqPhysics/FloquetBerryHolonomyMathlib.lean"
  "lean/TopologicalNoneqPhysics/FloquetBerryHolonomyStandalone.lean"
  "lean/TopologicalNoneqPhysics/FokkerPlanckLangevinMathlib.lean"
  "lean/TopologicalNoneqPhysics/FokkerPlanckLangevinStandalone.lean"
  "lean/TopologicalNoneqPhysics/GenericMetriplecticMathlib.lean"
  "lean/TopologicalNoneqPhysics/GenericMetriplecticStandalone.lean"
  "lean/TopologicalNoneqPhysics/LiePoissonNambuMathlib.lean"
  "lean/TopologicalNoneqPhysics/LiePoissonNambuStandalone.lean"
  "lean/TopologicalNoneqPhysics/StochasticThermoMathlib.lean"
  "lean/TopologicalNoneqPhysics/StochasticThermoStandalone.lean"
  "lean/TopologicalNoneqPhysics/MagneticLaplacianChiralMathlib.lean"
  "lean/TopologicalNoneqPhysics/MagneticLaplacianChiralStandalone.lean"
  "lean/TopologicalNoneqPhysics/TemperleyLiebAnyonMathlib.lean"
  "lean/TopologicalNoneqPhysics/TemperleyLiebAnyonStandalone.lean"
  "lean/TopologicalNoneqPhysics/KdvHirotaSolitonMathlib.lean"
  "lean/TopologicalNoneqPhysics/KdvHirotaSolitonStandalone.lean"
  "lean/TopologicalNoneqPhysics/KitaevMajoranaChainMathlib.lean"
  "lean/TopologicalNoneqPhysics/KitaevMajoranaChainStandalone.lean"
  "lean/TopologicalNoneqPhysics/QuantumWalkGroverMathlib.lean"
  "lean/TopologicalNoneqPhysics/QuantumWalkGroverStandalone.lean"
  "lean/TopologicalNoneqPhysics/GaussAgmEllipticMathlib.lean"
  "lean/TopologicalNoneqPhysics/GaussAgmEllipticStandalone.lean"
  "lean/TopologicalNoneqPhysics/AndersonLocalizationTransferMathlib.lean"
  "lean/TopologicalNoneqPhysics/AndersonLocalizationTransferStandalone.lean"
  "lean/TopologicalNoneqPhysics/KeplerLrlSymplecticMathlib.lean"
  "lean/TopologicalNoneqPhysics/KeplerLrlSymplecticStandalone.lean"
  "lean/TopologicalNoneqPhysics/NoetherSymmetryConservationMathlib.lean"
  "lean/TopologicalNoneqPhysics/NoetherSymmetryConservationStandalone.lean"
  "lean/TopologicalNoneqPhysics/QuantumTunnelingTransferMathlib.lean"
  "lean/TopologicalNoneqPhysics/QuantumTunnelingTransferStandalone.lean"
  "lean/TopologicalNoneqPhysics/CarnotClausiusThermoMathlib.lean"
  "lean/TopologicalNoneqPhysics/CarnotClausiusThermoStandalone.lean"
  "lean/TopologicalNoneqPhysics/LorentzMinkowskiBoostMathlib.lean"
  "lean/TopologicalNoneqPhysics/LorentzMinkowskiBoostStandalone.lean"
  "lean/TopologicalNoneqPhysics/TuringGrayScottDiffusionMathlib.lean"
  "lean/TopologicalNoneqPhysics/TuringGrayScottDiffusionStandalone.lean"
  "lean/TopologicalNoneqPhysics/HamiltonJacobiSymplecticMathlib.lean"
  "lean/TopologicalNoneqPhysics/HamiltonJacobiSymplecticStandalone.lean"
  "lean/TopologicalNoneqPhysics/OnsagerReciprocalLinearRespMathlib.lean"
  "lean/TopologicalNoneqPhysics/OnsagerReciprocalLinearRespStandalone.lean"
  "lean/TopologicalNoneqPhysics/GronwallBellmanPeanoOdeMathlib.lean"
  "lean/TopologicalNoneqPhysics/GronwallBellmanPeanoOdeStandalone.lean"
  "lean/TopologicalNoneqPhysics/ChernSimonsBerryCurvatureMathlib.lean"
  "lean/TopologicalNoneqPhysics/ChernSimonsBerryCurvatureStandalone.lean"
  "lean/TopologicalNoneqPhysics/KramersEscapeArrheniusBarrierMathlib.lean"
  "lean/TopologicalNoneqPhysics/KramersEscapeArrheniusBarrierStandalone.lean"
  "lean/TopologicalNoneqPhysics/FermiDiracSommerfeldGasMathlib.lean"
  "lean/TopologicalNoneqPhysics/FermiDiracSommerfeldGasStandalone.lean"
  "lean/TopologicalNoneqPhysics/LandauerSzilardErasureBoundMathlib.lean"
  "lean/TopologicalNoneqPhysics/LandauerSzilardErasureBoundStandalone.lean"
  "lean/TopologicalNoneqPhysics/TrotterSuzukiLieSplittingMathlib.lean"
  "lean/TopologicalNoneqPhysics/TrotterSuzukiLieSplittingStandalone.lean"
  "lean/TopologicalNoneqPhysics/LindbladGkslOpenQuantumMathlib.lean"
  "lean/TopologicalNoneqPhysics/LindbladGkslOpenQuantumStandalone.lean"
  "lean/TopologicalNoneqPhysics/TsirelsonChshBellBoundMathlib.lean"
  "lean/TopologicalNoneqPhysics/TsirelsonChshBellBoundStandalone.lean"
  "lean/TopologicalNoneqPhysics/GinzburgLandauSymmetryBreakMathlib.lean"
  "lean/TopologicalNoneqPhysics/GinzburgLandauSymmetryBreakStandalone.lean"
  "lean/TopologicalNoneqPhysics/KosterlitzThoulessVortexMathlib.lean"
  "lean/TopologicalNoneqPhysics/KosterlitzThoulessVortexStandalone.lean"
  "lean/TopologicalNoneqPhysics/StinespringKrausChannelMathlib.lean"
  "lean/TopologicalNoneqPhysics/StinespringKrausChannelStandalone.lean"
  "lean/TopologicalNoneqPhysics/KestenPercolationBond2dMathlib.lean"
  "lean/TopologicalNoneqPhysics/KestenPercolationBond2dStandalone.lean"
  "lean/TopologicalNoneqPhysics/HaldaneChernInsulatorMathlib.lean"
  "lean/TopologicalNoneqPhysics/HaldaneChernInsulatorStandalone.lean"
  "lean/TopologicalNoneqPhysics/CalogeroMoserIntegrableMathlib.lean"
  "lean/TopologicalNoneqPhysics/CalogeroMoserIntegrableStandalone.lean"
  "lean/TopologicalNoneqPhysics/PottsSpinModelTransferMathlib.lean"
  "lean/TopologicalNoneqPhysics/PottsSpinModelTransferStandalone.lean"
  "lean/TopologicalNoneqPhysics/GleasonFrameQuantumProbMathlib.lean"
  "lean/TopologicalNoneqPhysics/GleasonFrameQuantumProbStandalone.lean"
  "lean/TopologicalNoneqPhysics/PainleveTranscendentIsoMathlib.lean"
  "lean/TopologicalNoneqPhysics/PainleveTranscendentIsoStandalone.lean"
  "lean/TopologicalNoneqPhysics/ClebschGordanRacahSpinMathlib.lean"
  "lean/TopologicalNoneqPhysics/ClebschGordanRacahSpinStandalone.lean"
  "lean/TopologicalNoneqPhysics/AtiyahSingerDiracMathlib.lean"
  "lean/TopologicalNoneqPhysics/AtiyahSingerDiracStandalone.lean"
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
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/TopologicalPhotonicsStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/IntegrableLaxTodaStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/FloquetBerryHolonomyStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/FokkerPlanckLangevinStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/GenericMetriplecticStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/LiePoissonNambuStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/StochasticThermoStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/MagneticLaplacianChiralStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/TemperleyLiebAnyonStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/KdvHirotaSolitonStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/KitaevMajoranaChainStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/QuantumWalkGroverStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/GaussAgmEllipticStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/AndersonLocalizationTransferStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/KeplerLrlSymplecticStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/NoetherSymmetryConservationStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/QuantumTunnelingTransferStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/CarnotClausiusThermoStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/LorentzMinkowskiBoostStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/TuringGrayScottDiffusionStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/HamiltonJacobiSymplecticStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/OnsagerReciprocalLinearRespStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/GronwallBellmanPeanoOdeStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/ChernSimonsBerryCurvatureStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/KramersEscapeArrheniusBarrierStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/FermiDiracSommerfeldGasStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/LandauerSzilardErasureBoundStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/TrotterSuzukiLieSplittingStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/LindbladGkslOpenQuantumStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/TsirelsonChshBellBoundStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/GinzburgLandauSymmetryBreakStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/KosterlitzThoulessVortexStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/StinespringKrausChannelStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/KestenPercolationBond2dStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/HaldaneChernInsulatorStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/CalogeroMoserIntegrableStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/PottsSpinModelTransferStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/GleasonFrameQuantumProbStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/PainleveTranscendentIsoStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/ClebschGordanRacahSpinStandalone.lean"
  "$LEAN_BIN" "lean/TopologicalNoneqPhysics/AtiyahSingerDiracStandalone.lean"
  echo "PASS: all 41 standalone Zero-Mathlib Lean 4 modules verified cleanly."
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/topological_and_nonequilibrium_physics_target
  echo "PASS: All 41 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
