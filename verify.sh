#!/usr/bin/env bash
# Use this project by default or pass a trusted Mathlib project as the first argument.
set -euo pipefail
src="$(cd -- "$(dirname -- "$0")" && pwd)"
project="${1:-$src}"
build="$(mktemp -d "${TMPDIR:-/tmp}/chowla.XXXXXXXX")"
build="$(cd "$build" && pwd)"
cp "$src/ChowlaQuarter.lean" "$build/"
cd "$project"
unset LEAN_PATH
lake env lean --version
if [[ -e .lake/packages/mathlib/.git ]]; then
  echo "Mathlib $(git -C .lake/packages/mathlib rev-parse HEAD)"
fi
(cd "$build" && sha256sum ChowlaQuarter.lean)
# Place the new object file first, even if a previous lake build exists.
paths="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$build:$paths"
lean -DwarningAsError=true -R "$build" -o "$build/ChowlaQuarter.olean" "$build/ChowlaQuarter.lean" | tee "$build/lean.txt"
for name in chowla_floor chowla_quarter chowla_radians; do
  grep -Fxq "'PhasePath.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/lean.txt"
done
leanchecker -v ChowlaQuarter | tee "$build/checker.txt"
grep -Fxq 'replaying ChowlaQuarter' "$build/checker.txt"
echo "PASS: compilation, axiom lists and kernel replay of ChowlaQuarter."
