#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$here/"{Separation,GraphRows,GraphWitness,GraphFinite,IntegerMain,CycleRigidity,GraphRigidity,ProductWord,BaseCapacity,MinOrder}.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=.
lean --version
for module in Separation GraphRows GraphWitness GraphFinite; do
    lean -o "$module.olean" "$module.lean"
done
lean IntegerMain.lean

lean -o CycleRigidity.olean CycleRigidity.lean
lean GraphRigidity.lean
lean -o ProductWord.olean ProductWord.lean
lean BaseCapacity.lean
lean MinOrder.lean
