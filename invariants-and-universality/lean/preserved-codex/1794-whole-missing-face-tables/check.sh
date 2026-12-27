#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_depot.py
: "${LEAN_PATH:?Set LEAN_PATH to the exact predecessor and package object directories}"
lean --version | grep -F 'version 4.35.0,'
build=$(mktemp -d)
printf 'Using fresh output directory %s\n' "$build"
export LEAN_NUM_THREADS=2 LEAN_PATH="$build:$LEAN_PATH"
cd src
while IFS= read -r m; do
  lean -j2 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$build/$m.olean" "$m.lean" > "$build/$m.log" 2>&1
  cmp "$build/$m.log" "../verified/$m.log"
  leanchecker --verbose "$m" > "$build/$m.kernel" 2>&1
  cmp "$build/$m.kernel" "../verified/$m.kernel"
  printf 'verified %s\n' "$m"
done < <(cat ../order; printf 'AuditOrdinaryFaces1794\n')
