#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 assemble.py --check
lean --version
echo "Compiling CircleCoreDirect.lean with warnings treated as errors"
lean -j 5 -DwarningAsError=true CircleCoreDirect.lean
echo "PASS standalone"
if [[ "${1:-}" == "--modules" ]]; then
    out="$(mktemp -d)"
    trap 'rm -rf "$out"' EXIT
    export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
    lean -j 5 -DwarningAsError=true -o "$out/Directional72.olean" base/Directional72.lean
    for name in Slice Signs Disjoint Compress OrbitRows Average Families Optimize Boundary Residual Threshold Improve Descent Result; do
        lean -j 5 -DwarningAsError=true -o "$out/$name.olean" "extensions/$name.lean"
        echo "PASS $name"
    done
fi
