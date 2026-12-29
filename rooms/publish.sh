#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
node rooms/test.mjs
node experiments/check-patterns.mjs
python3 -B check.py
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
git clone --depth 1 --branch main https://github.com/limingze091-hash/MathForge.git "$dir"
test "$(git -C "$dir" rev-parse HEAD)" = 3864c16019444be67ab5d56e885e90c912eb7fc1 || { echo "Main changed. Review and merge manually."; exit 1; }
cp -R .github docs experiments CONTRIBUTING.md .gitignore README.md CONTRIBUTIONS.md MathForge-Invitation.pdf MathForge.html Tree.json archive check-lean.mjs check.py offline.py research site vercel.json workshop api rooms ROOMS.md "$dir/"
git -C "$dir" add -A
git -C "$dir" commit -m "Connect pattern discoveries and add the research journal and elementary proof"
git -C "$dir" push origin HEAD:main
