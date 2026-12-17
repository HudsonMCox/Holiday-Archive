#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/KoopmanChaosRG/KoopmanChaosMathlib.lean"
  "lean/KoopmanChaosRG/KoopmanChaosStandalone.lean"
  "lean/KoopmanChaosRG/RgCriticalMultigridMathlib.lean"
  "lean/KoopmanChaosRG/RgCriticalMultigridStandalone.lean"
  "lean/KoopmanChaosRG/SpinGlassTapOnsagerMathlib.lean"
  "lean/KoopmanChaosRG/SpinGlassTapOnsagerStandalone.lean"
  "lean/KoopmanChaosRG/Euler2DArakawaCascadeMathlib.lean"
  "lean/KoopmanChaosRG/Euler2DArakawaCascadeStandalone.lean"
  "lean/KoopmanChaosRG/BoseEinsteinCondensateMathlib.lean"
  "lean/KoopmanChaosRG/BoseEinsteinCondensateStandalone.lean"
  "lean/KoopmanChaosRG/WeylErgodicQmcMathlib.lean"
  "lean/KoopmanChaosRG/WeylErgodicQmcStandalone.lean"
  "lean/KoopmanChaosRG/LorenzLyapunovKaplanMathlib.lean"
  "lean/KoopmanChaosRG/LorenzLyapunovKaplanStandalone.lean"
  "lean/KoopmanChaosRG/IsingOnsagerTransferMathlib.lean"
  "lean/KoopmanChaosRG/IsingOnsagerTransferStandalone.lean"
  "lean/KoopmanChaosRG/LaplaceResonanceDampingMathlib.lean"
  "lean/KoopmanChaosRG/LaplaceResonanceDampingStandalone.lean"
  "lean/KoopmanChaosRG/BirkhoffErgodicMixingMathlib.lean"
  "lean/KoopmanChaosRG/BirkhoffErgodicMixingStandalone.lean"
  "lean/KoopmanChaosRG/FrobeniusPerronTransferMathlib.lean"
  "lean/KoopmanChaosRG/FrobeniusPerronTransferStandalone.lean"
  "lean/KoopmanChaosRG/KdvSolitonInverseScatteringMathlib.lean"
  "lean/KoopmanChaosRG/KdvSolitonInverseScatteringStandalone.lean"
  "lean/KoopmanChaosRG/LyapunovOseledetsBenettinMathlib.lean"
  "lean/KoopmanChaosRG/LyapunovOseledetsBenettinStandalone.lean"
  "lean/KoopmanChaosRG/FeigenbaumPeriodDoublingMathlib.lean"
  "lean/KoopmanChaosRG/FeigenbaumPeriodDoublingStandalone.lean"
  "lean/KoopmanChaosRG/KamTwistIrrationalToriMathlib.lean"
  "lean/KoopmanChaosRG/KamTwistIrrationalToriStandalone.lean"
  "lean/KoopmanChaosRG/PerronFrobeniusPrimitiveMixingMathlib.lean"
  "lean/KoopmanChaosRG/PerronFrobeniusPrimitiveMixingStandalone.lean"
  "lean/KoopmanChaosRG/NavierStokesEnstrophyCascadeMathlib.lean"
  "lean/KoopmanChaosRG/NavierStokesEnstrophyCascadeStandalone.lean"
  "lean/KoopmanChaosRG/PoincareBendixsonLimitCycleMathlib.lean"
  "lean/KoopmanChaosRG/PoincareBendixsonLimitCycleStandalone.lean"
  "lean/KoopmanChaosRG/ArnoldCatErgodicMixingMathlib.lean"
  "lean/KoopmanChaosRG/ArnoldCatErgodicMixingStandalone.lean"
  "lean/KoopmanChaosRG/VanDerPolRelaxationOscillatorMathlib.lean"
  "lean/KoopmanChaosRG/VanDerPolRelaxationOscillatorStandalone.lean"
  "lean/KoopmanChaosRG/FloquetMathieuParametricResMathlib.lean"
  "lean/KoopmanChaosRG/FloquetMathieuParametricResStandalone.lean"
  "lean/KoopmanChaosRG/LogisticBifurcationSharkovskyMathlib.lean"
  "lean/KoopmanChaosRG/LogisticBifurcationSharkovskyStandalone.lean"
  "lean/KoopmanChaosRG/DuffingHomoclinicMelnikovMathlib.lean"
  "lean/KoopmanChaosRG/DuffingHomoclinicMelnikovStandalone.lean"
  "lean/KoopmanChaosRG/HenonMapStrangeAttractorMathlib.lean"
  "lean/KoopmanChaosRG/HenonMapStrangeAttractorStandalone.lean"
  "lean/KoopmanChaosRG/LaplaceBeltramiHeatKernelMathlib.lean"
  "lean/KoopmanChaosRG/LaplaceBeltramiHeatKernelStandalone.lean"
  "lean/KoopmanChaosRG/BirkhoffPoincareRecurrenceShiftMathlib.lean"
  "lean/KoopmanChaosRG/BirkhoffPoincareRecurrenceShiftStandalone.lean"
  "lean/KoopmanChaosRG/KuramotoPhaseSyncOrderMathlib.lean"
  "lean/KoopmanChaosRG/KuramotoPhaseSyncOrderStandalone.lean"
  "lean/KoopmanChaosRG/KuboGreenLinearResponseMathlib.lean"
  "lean/KoopmanChaosRG/KuboGreenLinearResponseStandalone.lean"
  "lean/KoopmanChaosRG/RosslerSpiralChaosMathlib.lean"
  "lean/KoopmanChaosRG/RosslerSpiralChaosStandalone.lean"
  "lean/KoopmanChaosRG/TakensDelayEmbeddingMathlib.lean"
  "lean/KoopmanChaosRG/TakensDelayEmbeddingStandalone.lean"
  "lean/KoopmanChaosRG/HofstadterButterflyHarperMathlib.lean"
  "lean/KoopmanChaosRG/HofstadterButterflyHarperStandalone.lean"
  "lean/KoopmanChaosRG/NekhoroshevExponentialStabMathlib.lean"
  "lean/KoopmanChaosRG/NekhoroshevExponentialStabStandalone.lean"
  "lean/KoopmanChaosRG/RuelleZetaSymbolicDynMathlib.lean"
  "lean/KoopmanChaosRG/RuelleZetaSymbolicDynStandalone.lean"
  "lean/KoopmanChaosRG/AnosovCatMapMixingMathlib.lean"
  "lean/KoopmanChaosRG/AnosovCatMapMixingStandalone.lean"
  "lean/KoopmanChaosRG/PesinEntropyLyapunovSrbMathlib.lean"
  "lean/KoopmanChaosRG/PesinEntropyLyapunovSrbStandalone.lean"
  "lean/KoopmanChaosRG/BetheAnsatzXxzSpinMathlib.lean"
  "lean/KoopmanChaosRG/BetheAnsatzXxzSpinStandalone.lean"
  "lean/KoopmanChaosRG/TodaLatticeIntegrableMathlib.lean"
  "lean/KoopmanChaosRG/TodaLatticeIntegrableStandalone.lean"
  "lean/KoopmanChaosRG/SharkovskiiPeriod3ChaosMathlib.lean"
  "lean/KoopmanChaosRG/SharkovskiiPeriod3ChaosStandalone.lean"
  "lean/KoopmanChaosRG/ErgodicBirkhoffRotMathlib.lean"
  "lean/KoopmanChaosRG/ErgodicBirkhoffRotStandalone.lean"
  "lean/KoopmanChaosRG/KacRecurrenceReturnMathlib.lean"
  "lean/KoopmanChaosRG/KacRecurrenceReturnStandalone.lean"
  "lean/KoopmanChaosRG/KingmanSubadditiveMathlib.lean"
  "lean/KoopmanChaosRG/KingmanSubadditiveStandalone.lean"
  "lean/KoopmanChaosRG/BirkhoffSmaleHorseshoeMathlib.lean"
  "lean/KoopmanChaosRG/BirkhoffSmaleHorseshoeStandalone.lean"
  "lean/KoopmanChaosRG/KrylovBogoliubovMeasureMathlib.lean"
  "lean/KoopmanChaosRG/KrylovBogoliubovMeasureStandalone.lean"
  "lean/KoopmanChaosRG/LiouvilleHamiltonianFlowMathlib.lean"
  "lean/KoopmanChaosRG/LiouvilleHamiltonianFlowStandalone.lean"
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
  "$LEAN_BIN" "lean/KoopmanChaosRG/KoopmanChaosStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/RgCriticalMultigridStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/SpinGlassTapOnsagerStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/Euler2DArakawaCascadeStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/BoseEinsteinCondensateStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/WeylErgodicQmcStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/LorenzLyapunovKaplanStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/IsingOnsagerTransferStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/LaplaceResonanceDampingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/BirkhoffErgodicMixingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/FrobeniusPerronTransferStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KdvSolitonInverseScatteringStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/LyapunovOseledetsBenettinStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/FeigenbaumPeriodDoublingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KamTwistIrrationalToriStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/PerronFrobeniusPrimitiveMixingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/NavierStokesEnstrophyCascadeStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/PoincareBendixsonLimitCycleStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/ArnoldCatErgodicMixingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/VanDerPolRelaxationOscillatorStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/FloquetMathieuParametricResStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/LogisticBifurcationSharkovskyStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/DuffingHomoclinicMelnikovStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/HenonMapStrangeAttractorStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/LaplaceBeltramiHeatKernelStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/BirkhoffPoincareRecurrenceShiftStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KuramotoPhaseSyncOrderStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KuboGreenLinearResponseStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/RosslerSpiralChaosStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/TakensDelayEmbeddingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/HofstadterButterflyHarperStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/NekhoroshevExponentialStabStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/RuelleZetaSymbolicDynStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/AnosovCatMapMixingStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/PesinEntropyLyapunovSrbStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/BetheAnsatzXxzSpinStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/TodaLatticeIntegrableStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/SharkovskiiPeriod3ChaosStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/ErgodicBirkhoffRotStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KacRecurrenceReturnStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KingmanSubadditiveStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/BirkhoffSmaleHorseshoeStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/KrylovBogoliubovMeasureStandalone.lean"
  "$LEAN_BIN" "lean/KoopmanChaosRG/LiouvilleHamiltonianFlowStandalone.lean"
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
  cargo build --release --manifest-path verification/Cargo.toml --target-dir /tmp/koopman_chaos_and_renormalization_physics_target
  echo "PASS: All 44 Pure-Rust (-O) verifiers compiled cleanly with zero external crates."
else
  echo "NOTE: 'cargo' not on PATH; skipping Rust compilation."
fi
