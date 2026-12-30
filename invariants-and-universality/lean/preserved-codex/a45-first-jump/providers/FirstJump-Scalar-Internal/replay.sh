#!/usr/bin/env bash
# Private Lean recheck from the exact public A.4.3 provider directory.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
root="$(cd "${1:?Supply the a43-relative-randomness provider directory}" && pwd -P)"
source "$root/env.sh"
export LEAN_NUM_THREADS=2
out="$here/verification"
mkdir -p "$out/FirstJump/Scalar/Internal"
lean --version >"$out/Lean.txt"
cmp evidence/Lean.txt "$out/Lean.txt"
test "$(git -C "$RROOT" rev-parse HEAD)" = 770747973d3b438194ff8a0ca5c55c2ee43d281f
test "$(git -C "$DROOT/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
if [ -f SHA256SUMS ]; then sha256sum --quiet -c SHA256SUMS; fi
sha256sum --quiet -c evidence/Source.sha256
(
  cd "$RROOT"
  sha256sum --quiet -c SHA256SUMS
  if ! sha256sum --status -c "$here/evidence/PublicSources.sha256" 2>/dev/null; then
    python3 prepare.py --stock
  fi
  sha256sum --quiet -c "$here/evidence/PublicSources.sha256"
  if ! sha256sum --status -c "$here/evidence/PublicObjects.sha256" 2>/dev/null; then
    mkdir -p build/RR logs/final
    python3 "$here/providers.py" > "$out/ScalarInternal.mk"
    mapfile -t providers < <(sed 's#\.#/#g; s/^/build\//;s/$/.olean/' "$here/providers.txt")
    make -f StrictStock.mk -f "$out/ScalarInternal.mk" -j"${JOBS:-3}" "${providers[@]}"
  fi
  sha256sum --quiet -c "$here/evidence/PublicObjects.sha256"
)
export LEAN_PATH="$out:$RROOT/build"
for m in Grid Graph Order Mass Effective Minimum Fair Raster Law Open Density Null Choice Export Symmetry Precision; do
  echo "Checking FirstJump.Scalar.Internal.$m"
  lean -j2 -DwarningAsError=true -o "$out/FirstJump/Scalar/Internal/$m.olean" "FirstJump/Scalar/Internal/$m.lean"
done
lean -j2 -DwarningAsError=true -o "$out/FirstJump/Scalar/Internal.olean" FirstJump/Scalar/Internal.lean
lean -j2 -DwarningAsError=true -o "$out/FirstJump/Scalar/Internal/Receipt.olean" FirstJump/Scalar/Internal/Receipt.lean >"$out/Client.txt"
cmp evidence/Client.txt "$out/Client.txt"
(cd "$out" && sha256sum --quiet -c "$here/evidence/Objects.sha256")
export LEAN_NUM_THREADS=1
leanchecker --verbose FirstJump.Scalar.Internal >"$out/NamedReplay.txt" 2>&1
echo 'Named kernel replay exit 0' >>"$out/NamedReplay.txt"
diff -u <(sort evidence/NamedReplay.txt) <(sort "$out/NamedReplay.txt")
python3 verifier.py >"$out/LocalKernel.lean"
lean -DwarningAsError=true --run "$out/LocalKernel.lean" "$out" --replay >"$out/Kernel.txt" 2>&1
cmp evidence/Kernel.txt "$out/Kernel.txt"
cmp evidence/terms.tsv "$out/terms.tsv"
tail -1 "$out/Kernel.txt"
