#!/usr/bin/env bash
# Run in a new directory containing the delivered files. Use PATH for stock Lean.
set -euo pipefail
cd "$(dirname "$0")"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(git hash-object source-order.tsv)" = 9270c081e2de74ccde3efc75c7830d348cc6d91c
base="$(pwd)"
export LEAN_PATH="$base/obj:$base/deps"
mkdir -p deps obj logs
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
  run sha256sum source-order.tsv deps.tsv modules.txt verify.sh Audit.lean
  tail -n +2 deps.tsv | while read -r name path blob sha; do
    grep -Fqx "$(printf '%s\t%s\t%s\t%s' "$name" "$path" "$blob" "$sha")" source-order.tsv
    if [[ ! -e deps/$name.lean ]]; then
      test -n "${1:-}"
      git -C "$1" show "c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32:$path" > "deps/$name.lean"
    fi
    test "$(git hash-object "deps/$name.lean")" = "$blob"
    echo "$sha  deps/$name.lean" | sha256sum -c -
    if [[ ! -e deps/$name.olean ]]; then
      (cd deps && run lean -t0 -o "$name.olean" "$name.lean")
    fi
    sha256sum "deps/$name.lean" "deps/$name.olean"
  done
} > logs/inputs.log 2>&1
{
  while read -r n; do
    sha256sum "src/$n.lean"
    run lean -R src "${opts[@]}" -o "obj/$n.olean" "src/$n.lean"
    sha256sum "obj/$n.olean"
  done < modules.txt
} > logs/strict.log 2>&1
{
  while read -r n; do
    sha256sum "src/$n.lean" "obj/$n.olean"
    run leanchecker --verbose "$n"
  done < modules.txt
} > logs/kernel.log 2>&1
{
  sha256sum Audit.lean src/*.lean obj/*.olean
  run lean "${opts[@]}" Audit.lean
} > logs/audit.log 2>&1
echo "Checked IU863 counterexample reduction only. See logs/."
