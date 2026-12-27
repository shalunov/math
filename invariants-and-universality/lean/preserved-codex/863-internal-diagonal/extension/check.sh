#!/usr/bin/env bash
# Check only the seven new modules with compatible cached imports.
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
export LEAN_PATH="$PWD/obj:$PWD/public:$PWD/../obj:$PWD/../deps"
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
  run sha256sum "$(command -v lean)" "$(command -v leanchecker)"
  run sha256sum closure.tsv modules.txt check.sh inputs.py Audit.lean pins/* ../SHA256SUMS
  (cd .. && run sha256sum -c SHA256SUMS)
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
echo 'Checked the first clause and reduction of the second clause only.'
