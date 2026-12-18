#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Checking Lean 4 proof hygiene (zero sorry / admit / native_decide / custom axioms) ==="
LEAN_FILES=(
  "lean/ContactAmbitwistorGravity/TwistorObstructions.lean"
  "lean/ContactAmbitwistorGravity/BiTwistorMHVObstructions.lean"
  "lean/ContactAmbitwistorGravity/AmbitwistorDoublingThickening.lean"
  "lean/ContactAmbitwistorGravity/NonCompactSU22KreinObstructions.lean"
  "lean/ContactAmbitwistorGravity/GlobalThickeningAndInteriorHorizon.lean"
  "lean/ContactAmbitwistorGravity/RealSymplecticLegendrianDiamond.lean"
  "lean/ContactAmbitwistorGravity/ContactAmbitwistorReduction.lean"
  "lean/ContactAmbitwistorGravity/RealSymplecticGravityDynamics.lean"
  "lean/ContactAmbitwistorGravity/CausalHyperbolicitySingularity.lean"
  "lean/ContactAmbitwistorGravity/QuantumGravityUVBounds.lean"
  "lean/ContactAmbitwistorGravity/KerrSymplecticObservables.lean"
  "lean/ContactAmbitwistorGravity/GravitationalBootstrapAndInterferometry.lean"
  "lean/ContactAmbitwistorGravity/DeSitterSymplecticCosmology.lean"
  "lean/ContactAmbitwistorGravity/MicroscopicEntropyPhaseTransition.lean"
  "lean/ContactAmbitwistorGravity/ReggeBlackHoleSmatrixBounds.lean"
  "lean/ContactAmbitwistorGravity/DeSitterMatrixHorizonHamiltonian.lean"
  "lean/ContactAmbitwistorGravity/CelestialMellinAndAnomalyBounds.lean"
  "lean/ContactAmbitwistorGravity/CrossingSymmetricReggeBlackHole.lean"
  "lean/ContactAmbitwistorGravity/FuzzySphereLocalityAndSpin2.lean"
  "lean/ContactAmbitwistorGravity/LorentzianMicrocanonicalFeshbach.lean"
  "lean/ContactAmbitwistorGravity/StieltjesMandelstamPhragmenLindelof.lean"
  "lean/ContactAmbitwistorGravity/SymanzikUnimodularDiffeomorphisms.lean"
  "lean/ContactAmbitwistorGravity/MicroscopicMatrixETHDerivation.lean"
  "lean/ContactAmbitwistorGravity/LargeNOperatorContinuumLimit.lean"
  "lean/ContactAmbitwistorGravity/HyperfunctionJaffeSmatrixBounds.lean"
  "lean/ContactAmbitwistorGravity/MatrixGravitonBorelResurgence.lean"
)

python3 - "${LEAN_FILES[@]}" <<'PY'
import re, sys
bad_patterns = [
    (r'\bsorry\b', 'sorry'),
    (r'\badmit\b', 'admit'),
    (r'\bnative_decide\b', 'native_decide'),
    (r'^\s*axiom\b', 'custom axiom'),
]
total_theorems = 0
failed = False
for path in sys.argv[1:]:
    text = open(path, 'r', encoding='utf-8').read()
    text_nc = re.sub(r'/-.*?-/', '', text, flags=re.S)
    text_nc = re.sub(r'--.*', '', text_nc)
    for pat, label in bad_patterns:
        if re.search(pat, text_nc, flags=re.M):
            print(f"FAIL: found forbidden '{label}' in {path}")
            failed = True
    n_pub = len(re.findall(r'^theorem\s+', text_nc, flags=re.M))
    total_theorems += n_pub
    print(f"  {path}: {n_pub} public theorems")
if failed:
    sys.exit(1)
print(f"PASS: zero sorry / admit / native_decide / custom axioms across all {len(sys.argv)-1} modules ({total_theorems} public theorems).")
PY

echo "=== 2. Verifying full Mathlib4 Lake build (if cache present) ==="
if command -v lake >/dev/null 2>&1 && [ -d ".lake/packages/mathlib" ]; then
  lake build
  echo "PASS: Full Lake Mathlib4 build succeeded."
else
  echo "NOTE: Mathlib4 cache not fetched locally; run 'lake exe cache get && lake build' to verify Mathlib4 modules."
fi
