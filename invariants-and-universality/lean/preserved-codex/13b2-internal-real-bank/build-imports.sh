#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${OBJ:?Provide a new empty directory for dependencies}"
mkdir -p "$OBJ"
export LEAN_PATH="$(realpath "$OBJ")"
while read -r n src sha bytes; do
  f="dependencies/$n.lean"
  test "$(git hash-object "$f")" = "$sha"
  test "$(wc -c < "$f")" -eq "$bytes"
  if ! test -f "$OBJ/$n.olean"; then
    lean -j2 -t0 -DwarningAsError=true -R dependencies -o "$OBJ/$n.olean" "$f"
  fi
done < pins/closure.tsv
