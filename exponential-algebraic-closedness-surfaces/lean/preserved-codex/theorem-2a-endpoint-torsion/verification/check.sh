#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
unset LEAN_SRC_PATH
module=$1
shift
if [[ $# -eq 0 ]]; then echo 'Expected a module followed by fully qualified theorem names.' >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
lake_env=$(lake env)
export LEAN_PATH=$(printf '%s\n' "$lake_env" | sed -n 's/^LEAN_PATH=//p')
unset lake_env
test -n "$LEAN_PATH"
lean --version | grep -F 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
git -C .lake/packages/mathlib rev-parse HEAD | grep -Fx '56a005855ea17e0b0958f73ec801ae140b0a1679'
mkdir -p .lake/build/lib/lean
sha256sum "$module.lean" "$here/Replay.lean" "$here/check.sh"
lean -j1 -o ".lake/build/lib/lean/$module.olean" "$module.lean"
printf 'import %s\n' "$module" >".lake/build/$module-audit.lean"
for t in "$@"; do
  printf '#check %s\n#print axioms %s\n' "$t" "$t" >>".lake/build/$module-audit.lean"
done
lean -j1 ".lake/build/$module-audit.lean"
lean -j1 --run "$here/Replay.lean" "$module" "$@"
