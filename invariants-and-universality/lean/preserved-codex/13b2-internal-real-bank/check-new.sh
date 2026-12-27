#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${OBJ:?Provide a directory of dependency oleans on Lean 4.35.0}"
export LEAN_PATH="$(realpath "$OBJ")"
out="${OUT:-./recheck}"
mkdir -p "$out"
lean --version | tee "$out/lean-version.txt"
grep -Fq 'version 4.35.0,' "$out/lean-version.txt"
while read -r m path gitblob bytes; do
  test -f "$OBJ/$m.olean"
  test "$(git hash-object "dependencies/$m.lean")" = "$gitblob"
  test "$(wc -c < "dependencies/$m.lean")" -eq "$bytes"
done < pins/closure.tsv
while read -r m; do
  echo "lean -j2 -t0 -DwarningAsError=true -R src -o OBJ/$m.olean src/$m.lean"
  lean -j2 -t0 -DwarningAsError=true -R src -o "$OBJ/$m.olean" "src/$m.lean"
  echo "strict OK $m"
  sha256sum "src/$m.lean"
  (cd "$OBJ"; sha256sum "$m.olean")
done < pins/new-order.txt > "$out/strict.log" 2>&1
while read -r m; do
  echo "leanchecker --verbose $m"
  leanchecker --verbose "$m"
  echo "kernel OK $m"
done < pins/new-order.txt > "$out/kernel.log" 2>&1
lean -j2 -t0 -DwarningAsError=true -R audit audit/Axioms.lean > "$out/axioms.log" 2>&1
python3 audit/verify.py "$out"
lean -j2 -t0 -DwarningAsError=true -R audit audit/Statement.lean > "$out/statement.log" 2>&1
echo 'leanchecker --verbose --fresh IU13B2InternalTransfinite' > "$out/fresh.log"
leanchecker --verbose --fresh IU13B2InternalTransfinite >> "$out/fresh.log" 2>&1
echo 'fresh kernel OK IU13B2InternalTransfinite' >> "$out/fresh.log"
