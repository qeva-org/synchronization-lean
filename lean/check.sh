#!/usr/bin/env bash
# Run from any directory with Lean 4.29.1 (including leanchecker) on PATH.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
case "$(lean --version)" in
  *"version 4.29.1,"*) ;;
  *) echo "Reproducible replay requires Lean 4.29.1." >&2; exit 1 ;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
set -- Compiler Cost Witness Decision Bridge Rigidity Upper Count ClockLink Final Padded Growth Intersection Compression Audit
for mod in "$@"; do
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean" | tee "$build/$mod.log"
done
if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$build"/*.log; then exit 1; fi
# Replay the compiled declarations against their imports with the Lean kernel.
leanchecker -v "$@"
