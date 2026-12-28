#!/usr/bin/env bash
# Run from a Mathlib v4.19.0 project, with Lean 4.19.0 on PATH.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$src"/{Barrow,Cyclic,Polar}.lean "$tmp/"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lake env lean --root="$tmp" -o "$tmp/Barrow.olean" "$tmp/Barrow.lean"
lake env lean --root="$tmp" -o "$tmp/Cyclic.olean" "$tmp/Cyclic.lean"
lake env lean --root="$tmp" "$tmp/Polar.lean"
