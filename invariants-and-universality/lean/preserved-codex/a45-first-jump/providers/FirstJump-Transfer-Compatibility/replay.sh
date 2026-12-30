#!/usr/bin/env bash
# Rebuild the exact integration sources against the pinned A.4.3, Minima and Transfer.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
out="${OUT:-recheck}"
: "${A43:?Set A43 to the absolute path of the published A.4.3 build root}"
: "${LEAD:?Set LEAD to the integration source root at f6845389}"
: "${TRANSFER:?Set TRANSFER to the private internal Transfer package at 616e8ec}"
transferBuild="${TRANSFER_BUILD:-$TRANSFER/recheck}"
source "$A43/env.sh"
cd "$root"
obj="$root/$out/oleans"
mkdir -p "$obj/FirstJump/Transfer"
export LEAN_PATH="$obj:$RROOT/build" LEAN_NUM_THREADS=2
lean --version | tee "$out/Lean.txt"
grep -q 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/Lean.txt"
if [[ -r SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
( cd "$RROOT"; sha256sum --quiet -c "$root/receipts/PublicObjects.sha256" )
(
  cd "$LEAD"
  echo 'af2bde69ab4c2d4a248826021f068337b911a7f2a42104fb780b52ad7c9125be  INTEGRATION.sha256.original' | sha256sum -c -
  sha256sum --quiet -c "$root/receipts/LeadSources.sha256"
)
(
  cd "$TRANSFER"
  echo '359186bef9e30258d6b779272b8eca2c0a6abad2b56590b619d496e3b3e48bab  SHA256SUMS.original' | sha256sum -c -
  sha256sum --quiet -c SHA256SUMS
  cd "$transferBuild/oleans"
  for m in Minima Transfer; do
    sha256sum --quiet -c "$root/receipts/$m.sha256"
    while read -r hash file; do
      mkdir -p "$obj/$(dirname "$file")"
      cp -- "$file" "$obj/$file"
    done < "$root/receipts/$m.sha256"
  done
)
if grep -Enrw 'sorry|admit|axiom|unsafe|opaque|native_decide' FirstJump CompatibilityClient.lean; then
  echo "Proof source scan failed" >&2
  exit 1
fi
(
  cd "$LEAD"
  for m in InternalCore InternalSpec AttainmentInternal SingletonInternal SimulationInternal CutsInternal MassInternal SlackInternal TrialsInternal PackedInternal BoundInternal HitInternal JointInternal CompactInternal ReadbackInternal GenericInternal AD MinimumReceiver; do
    if [[ -n "${LEAD_OBJECTS:-}" ]]; then
      cp "$LEAD_OBJECTS/FirstJump/$m.olean" "$obj/FirstJump/$m.olean"
    else
      lean -j2 -DwarningAsError=true -o "$obj/FirstJump/$m.olean" "FirstJump/$m.lean"
    fi
    echo "OK FirstJump.$m"
  done
  cd "$obj"
  sha256sum --quiet -c "$root/receipts/LeadObjects.sha256"
  sha256sum --quiet -c "$root/receipts/PinnedLeadObjects.sha256"
) | tee "$out/LeadBuild.txt"
(
  for m in NameCuts Presentations Normalized Programs Compatibility; do
    file="FirstJump/Transfer/$m"
    lean -j2 -DwarningAsError=true -o "$obj/$file.olean" "$file.lean"
    echo "OK FirstJump.Transfer.$m"
  done
) | tee "$out/Build.txt"
lean -j2 -DwarningAsError=true -o "$obj/CompatibilityClient.olean" CompatibilityClient.lean > "$out/Client.txt"
(cd "$obj"; sha256sum FirstJump/Transfer/{NameCuts,Presentations,Normalized,Programs,Compatibility}.olean CompatibilityClient.olean > ../Objects.sha256)
LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Transfer.NameCuts FirstJump.Transfer.Presentations FirstJump.Transfer.Normalized FirstJump.Transfer.Programs FirstJump.Transfer.Compatibility CompatibilityClient >"$out/Named.txt" 2>&1
echo 'Named kernel replay exit 0' >> "$out/Named.txt"
lean -DwarningAsError=true --run CompatibilityKernel.lean "$out" --replay > "$out/Kernel.txt" 2>&1
tail -1 "$out/Kernel.txt"
for name in Lean.txt LeadBuild.txt Build.txt Client.txt Objects.sha256 Kernel.txt terms.tsv; do
  if [[ "$out" != receipts && -r "receipts/$name" ]]; then cmp "$out/$name" "receipts/$name"; fi
done
if [[ "$out" != receipts && -r receipts/Named.txt ]]; then
  diff -u <(sort receipts/Named.txt) <(sort "$out/Named.txt")
fi
if [[ "${1:-}" == --stock-fresh ]]; then
  LEAN_NUM_THREADS=1 leanchecker --fresh --verbose CompatibilityClient > "$out/StockFresh.txt" 2>&1
  echo 'Stock empty kernel replay exit 0' >> "$out/StockFresh.txt"
fi
