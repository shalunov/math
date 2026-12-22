#!/usr/bin/env bash
# Rebuild this source closure in a fresh temp directory; no old lane objects are read.
set -euo pipefail
cd -- "$(dirname -- "$0")"
mode=${1:-all}
case "$mode" in core | all) ;; *) printf 'usage: %s [core|all]\n' "$0" >&2; exit 2;; esac
: "${MATHLIB435:?Set MATHLIB435 to the pinned, built Mathlib checkout}"
lean_exe=${LEAN435:-lean}
pin=56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(git -C "$MATHLIB435" rev-parse HEAD)" = "$pin"
"$lean_exe" --version | grep -F 'version 4.35.0' | grep -F eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test -d "$MATHLIB435/.lake/build/lib/lean/Mathlib"
out="$(mktemp -d "${TMPDIR:-/tmp}/iu-transport-clean.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
unset LEAN_SRC_PATH
export LEAN_PATH="$out:$MATHLIB435/.lake/build/lib/lean"
for package in "$MATHLIB435"/.lake/packages/*; do
  if [[ -d "$package/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
compile_list() {
  while IFS= read -r source; do
    [[ -n "$source" ]] || continue
    output="$out/${source%.lean}.olean"
    mkdir -p -- "$(dirname -- "$output")"
    printf 'Checking %s\n' "$source"
    "$lean_exe" "${flags[@]}" -R "$PWD" -o "$output" "$source"
  done < "$1"
}
compile_list build-core.txt
if [[ "$mode" == all ]]; then
  compile_list build-converses.txt
fi
check_replay() {
  "$lean_exe" "${flags[@]}" -R "$PWD" "$1" | tee "$out/receipt.txt"
  python3 - "$out/receipt.txt" "$2" <<'PY'
import re, sys
text = open(sys.argv[1], encoding='utf-8').read()
entries = re.findall(r"^'(.+?)' depends on axioms: \[([^\]]*)\]", text, re.M | re.S)
assert len(entries) == int(sys.argv[2]), "missing expected theorem axiom checks"
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(x.strip() for x in axioms.split(",")) <= allowed for _, axioms in entries), "unexpected axiom"
PY
}
check_replay ReplayCore.lean 5
if [[ "$mode" == all ]]; then
  check_replay ReplayConverses.lean 7
fi
