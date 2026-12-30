#!/usr/bin/env bash
# Private verification from preserved A.4.3 at the pinned revision.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
root="$(cd "${1:?Pass the a43-relative-randomness directory as the first argument}" && pwd -P)"
source "$root/env.sh"
export LEAN_NUM_THREADS=3
mkdir -p verification/FirstJump/Scalar
out="$here/verification"
lean --version | tee "$out/Lean.txt"
grep -q eb6cafb7290e8bd5f2937522d8d804f58f02bafc "$out/Lean.txt"
test "$(git -C "$DROOT/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(git -C "$RROOT" rev-parse HEAD)" = 770747973d3b438194ff8a0ca5c55c2ee43d281f
if [ -f SHA256SUMS ]; then sha256sum --quiet -c SHA256SUMS; fi
(
  cd "$RROOT"
  sha256sum --quiet -c SHA256SUMS
  if ! sha256sum --status -c "$here/evidence/PublicObjects.sha256" 2>/dev/null; then
    mkdir -p logs/final build/RR
    python3 prepare.py --stock
    python3 "$here/providers.py" > "$out/Scalar.mk"
    make -f StrictStock.mk -f "$out/Scalar.mk" -j"${JOBS:-3}" build/RR/Binary.olean build/RR/Universal.olean build/PrintedRawMissingFairSplit841.olean
  fi
  sha256sum --quiet -c "$here/evidence/PublicObjects.sha256"
)
export LEAN_PATH="$out:$LEAN_PATH"
for m in Polynomial Volume Grid Binary Moving Tests Certificate Graph Projection Minimum Support; do
  echo "Checking FirstJump.Scalar.$m"
  lean -DwarningAsError=true -o "$out/FirstJump/Scalar/$m.olean" "FirstJump/Scalar/$m.lean"
done
lean -DwarningAsError=true -o "$out/FirstJump/Scalar.olean" FirstJump/Scalar.lean
lean -DwarningAsError=true -o "$out/FirstJump/Scalar/Receipt.olean" FirstJump/Scalar/Receipt.lean > "$out/Client.txt"
cmp evidence/Client.txt "$out/Client.txt"
(cd "$out" && sha256sum --quiet -c "$here/evidence/Objects.sha256")
export LEAN_NUM_THREADS=1
leanchecker --verbose FirstJump.Scalar > "$out/NamedReplay.txt" 2>&1
echo 'Named kernel replay exit 0' >> "$out/NamedReplay.txt"
diff -u <(sort evidence/NamedReplay.txt) <(sort "$out/NamedReplay.txt")
python3 verifier.py > "$out/LocalKernel.lean"
lean -DwarningAsError=true --run "$out/LocalKernel.lean" "$out" --replay > "$out/Kernel.txt" 2>&1
cmp evidence/Kernel.txt "$out/Kernel.txt"
cmp evidence/terms.tsv "$out/terms.tsv"
tail -1 "$out/Kernel.txt"
