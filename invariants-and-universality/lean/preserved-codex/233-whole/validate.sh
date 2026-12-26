#!/bin/bash
# Run from the package root, with LEAN_PATH including build and pinned
# Mathlib's complete Lake environment. Build the public modules first.
set -eu
export LEAN_NUM_THREADS=1
logs="${1:-recheck}"
mkdir -p "$logs"
strict=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
record() {
  path="$1"; shift
  (
    date -u +'%FT%TZ'
    lean --version
    printf 'LEAN_NUM_THREADS=%s ' "$LEAN_NUM_THREADS"
    printf '%q ' "$@"; printf '\n'
    status=0
    "$@" || status=$?
    printf 'exit=%d\n' "$status"
    exit "$status"
  ) > "$path" 2>&1
}
for n in IU233Analytic IU233Choice IU233Statement IU233Forward IU233Reduction IU233Converse IU233; do
  echo "Strict $n"
  record "$logs/$n.compile.log" lean "${strict[@]}" -R src -o build/$n.olean src/$n.lean
  sha256sum "src/$n.lean" "build/$n.olean" >> "$logs/$n.compile.log"
done
echo 'Axiom audit'
record "$logs/Audit233.axioms.log" lean "${strict[@]}" -R src src/Audit233.lean
sha256sum src/Audit233.lean >> "$logs/Audit233.axioms.log"
for n in IU233Analytic IU233Choice IU233Statement IU233Forward IU233Reduction IU233Converse IU233; do
  echo "Kernel $n"
  record "$logs/$n.kernel.log" leanchecker -v "$n"
  grep -Fxq "replaying $n" "$logs/$n.kernel.log"
  sha256sum "src/$n.lean" "build/$n.olean" >> "$logs/$n.kernel.log"
done
echo verified
