#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/"{Separation,GraphRows,GraphWitness,GraphFinite,IntegerMain}.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=.
lean --version
for module in Separation GraphRows GraphWitness GraphFinite; do
    lean -o "$module.olean" "$module.lean"
done
lean IntegerMain.lean
