#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?pass the mathlib4 checkout}"
lake env lean "$src/Adjacent.lean"
