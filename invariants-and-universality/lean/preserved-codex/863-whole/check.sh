#!/usr/bin/env bash
# The 107 imports stay frozen. Run only against an exact compatible cache.
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
export LEAN_PATH="$PWD/obj:$PWD/../second/obj:$PWD/../extension/obj:$PWD/../extension/public:$PWD/../obj:$PWD/../deps"
mkdir -p obj logs
opts=(-t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
run() {
  printf '+ ' ; printf '%q ' "$@"; printf '\n'
  local s=0
  "$@" || s=$?
  echo "exit=$s"
  return "$s"
}
{
  run lean --version
  run lean --githash
  run sha256sum "$(command -v lean)" "$(command -v leanchecker)"
  echo "LEAN_PATH=$LEAN_PATH"
  run sha256sum modules.txt check.sh inputs.py frozen.tsv Audit.lean
  run python3 inputs.py
} >logs/inputs.log 2>&1
{
  sha256sum logs/inputs.log
  while read -r n; do
    sha256sum "src/$n.lean"
    run lean -R src "${opts[@]}" -o "obj/$n.olean" "src/$n.lean"
    sha256sum "obj/$n.olean"
  done < modules.txt
} >logs/strict.log 2>&1
{
  sha256sum logs/strict.log
  while read -r n; do
    sha256sum "src/$n.lean" "obj/$n.olean"
    run leanchecker --verbose "$n"
  done < modules.txt
} >logs/kernel.log 2>&1
{
  sha256sum logs/kernel.log Audit.lean src/*.lean obj/*.olean
  run lean "${opts[@]}" Audit.lean
} >logs/audit.log 2>&1
echo 'Checked IU863.printed_inverse_fibers_8_6_3 and all 24 new modules.'
