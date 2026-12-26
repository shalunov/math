#!/bin/bash
# Start here with the pinned Lean executable on PATH.
set -eu
cd "$(dirname "$0")"
src=$(realpath "$1")
stock=$2
sha256sum --check SHA256SUMS
build=$(mktemp -d)
mkdir -p "$build/out" "$build/log"
echo "Receipt directory $build/log"
python3 checks/tree.py "$src" > "$build/log/stock.log"
python3 checks/order.py IURawComparisons842 | cmp - checks/order.tsv
bash checks/build.sh IURawComparisons842 "$build/out" "$stock" > "$build/log/strict.log" 2>&1
bash checks/audit.sh "$build/out" "$stock" "$build/log"
