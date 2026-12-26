#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
pin=56a005855ea17e0b0958f73ec801ae140b0a1679

run_checked() {
  printf '$'
  printf ' %q' "$@"
  printf '\n'
  "$@"
  printf 'exit 0\n'
}

date -u
run_checked lake env lean --version
test "$(lake env lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
run_checked git -C .lake/packages/mathlib rev-parse HEAD
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$pin"
run_checked git -C .lake/packages/mathlib status --porcelain
test -z "$(git -C .lake/packages/mathlib status --porcelain)"

# Standalone files added to an empty source tree.
run_checked sha256sum BinaryRange.lean Check.lean lean-toolchain lakefile.toml lake-manifest.json
run_checked wc -lc BinaryRange.lean Check.lean
for file in BinaryRange.lean Check.lean; do
  echo "Changed file (new) $file"
  # git diff --no-index returns 1 for new files. Whitespace faults print diagnostics.
  result=0
  diagnostics=$(git diff --no-index --check /dev/null "$file") || result=$?
  test "$result" -eq 1
  test -z "$diagnostics" || { echo "$diagnostics"; exit 1; }
  echo "git diff --no-index --check /dev/null $file returned $result, no diagnostics"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|axioms[[:space:]]*:=|opaque|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|macro|elab|set_option)([^[:alnum:]_]|$)' BinaryRange.lean Check.lean; then
  exit 1
fi
echo "Source scan passed"

# Re-elaborate both files from source in order using the pinned stock executable.
mkdir -p .lake/build/lib/lean
run_checked lake env lean -t0 -o .lake/build/lib/lean/BinaryRange.olean BinaryRange.lean
run_checked lake env lean -t0 -o .lake/build/lib/lean/Check.olean Check.lean
run_checked lake env leanchecker -v BinaryRange Check
echo "All checks passed"
date -u
