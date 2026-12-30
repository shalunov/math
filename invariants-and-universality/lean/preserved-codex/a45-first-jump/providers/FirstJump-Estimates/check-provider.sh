#!/usr/bin/env bash
# Compare narrowed Majorants interfaces against the originally supplied receipts.
set -euo pipefail
cd "$(dirname "$0")"
base="$(cd "${PUBLIC:?Set PUBLIC}" && pwd)"
up="$(cd "${UPSTREAM:?Set UPSTREAM}" && pwd)"
maj="$(cd "${MAJORANTS_SRC:?Set MAJORANTS_SRC}" && pwd)"
out="${OUT:-$PWD/build}"
mkdir -p "$out/receipts"
out="$(cd "$out" && pwd)"
export LEAN_PATH="$up:$base:${LEAN_PATH:?Supply Mathlib}"
verify_signatures() {
  local mod="$1" msg="$2" list="$3" file="$4"
  {
    echo "import $mod"
    echo "$msg"
    while IFS= read -r t; do echo "#check $t"; echo "#print axioms $t"; done <"$maj/$list"
  } >"$out/$file.lean"
  lean -j2 -DwarningAsError=true "$out/$file.lean" >"$out/$file.txt"
  cmp "$out/$file.txt" "$maj/evidence/$file.txt"
  (cd "$out" && sha256sum "$file.txt")
}
{
  verify_signatures FirstJump.Majorants '#print FirstJump.Majorants.Family' targets Signatures
  verify_signatures FirstJump.Majorants.Coding '#check FirstJump.Majorants.Family.codingField' coding-targets CodingSignatures
  echo 'Both original Majorants signature and axiom receipts match'
} >"$out/receipts/compatibility.log"
