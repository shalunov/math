#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
RR=${1:-../rr}
source "$RR/env.sh"
export LEAN_PATH="$ROOT/build:$LEAN_PATH"
export LEAN_NUM_THREADS=2
mkdir -p build/FirstJump/Minima evidence
lean --version | tee evidence/Lean.txt
grep -q 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' evidence/Lean.txt
(cd "$RROOT"; sha256sum -c "$ROOT/ProviderObjects.sha256") >evidence/Providers.txt
if grep -Enw 'sorry|admit|axiom|unsafe|opaque|native_decide' FirstJump/Minima.lean FirstJump/Minima/*.lean MinimaCheck.lean; then exit 1; fi
mods=(FirstJump.Minima.{Basic,Compact,LeftCE,Jump,Positive,Sections,Pair,UniversalJoint,Chain} FirstJump.Minima MinimaCheck)
for mod in "${mods[@]}"; do
  f=${mod//./\/}
  printf '%s\n' "$mod"
  lean -j2 -DwarningAsError=true -o "build/$f.olean" "$f.lean" | tee "build/$mod.log"
done
cp build/MinimaCheck.log evidence/Axioms.txt
lean -j2 -DwarningAsError=true MinimaAPI.lean >evidence/API.txt
sha256sum build/FirstJump/Minima/*.olean build/FirstJump/Minima.olean build/MinimaCheck.olean >evidence/Objects.sha256
LEAN_NUM_THREADS=1 leanchecker --verbose "${mods[@]}" >evidence/NamedReplay.txt 2>&1
echo 'Named kernel replay exit 0' >>evidence/NamedReplay.txt
lean -DwarningAsError=true --run MinimaReplay.lean evidence --replay >evidence/Kernel.txt 2>&1
tail -1 evidence/Kernel.txt
