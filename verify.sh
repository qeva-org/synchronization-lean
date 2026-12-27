#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case "${1:-all}" in
  all|proofs|tests) ;;
  *) echo "Usage: bash verify.sh [proofs|tests|all]" >&2; exit 2 ;;
esac
if [[ ${1:-all} != tests ]]; then
  (cd lean && bash check.sh) 2>&1 | tee "$tmp/replay.log"
  for path in lean/*.lean; do
    module=$(basename "$path" .lean)
    grep -Fqx "replaying $module" "$tmp/replay.log" || { echo "Missing replay for $module" >&2; exit 1; }
  done
  echo "All Lean modules replayed."
fi
if [[ ${1:-all} != proofs ]]; then
  python3 -B -S code/check_counter.py
  c++ -O3 -std=c++17 code/check_profiles.cpp -o "$tmp/profiles"
  "$tmp/profiles"
fi
