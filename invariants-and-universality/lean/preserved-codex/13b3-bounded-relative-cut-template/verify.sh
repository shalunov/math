set -euo pipefail; umask 077; export PATH=original-workspace/proof/lean/bin:$PATH; export ROOT=original-workspace/public-relative-schemas; export ML=original-workspace/proof/mathlib; cd "$ROOT"; export LEAN_PATH="$ROOT/template/out:$ROOT/skolem/out:$ROOT/tail/out:$ROOT/interpreted/out:$ROOT/class/out:$ROOT/pHistory/out:$ROOT/family/out:$ROOT/param/out:$ROOT/dual/out:$ROOT/width/out:$ROOT/addresses/out:$ROOT/multiplication/out:$ROOT/addition/out:$ROOT/orders/out:$ROOT/history/out:$ROOT/inside/out:$ROOT/inside/provider:$ROOT/obj:$ROOT/provider:$ROOT/stock:$ML/.lake/build/lib/lean:$(printf '%s:' "$ML"/.lake/packages/*/.lake/build/lib/lean)original-workspace/proof/lean/lib/lean"; opts=(-t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true -DmaxSynthPendingDepth=3); export N=IUActualRelativeCutTemplate; 
cd template
test ! -e "out/$N.olean"
test ! -e evidence/kernel.log
checked() {
  printf '$ %s\n' "$*"
  local status=0
  "$@" || status=$?
  printf 'exit %s\n' "$status"
  return "$status"
}
bind_inputs() {
  checked sha256sum "src/$N.lean" ../skolem/src/IUActualRelativeSamePointSkolem.lean ../skolem/out/IUActualRelativeSamePointSkolem.olean ../skolem/SHA256SUMS ../skolem/evidence/strict.log ../skolem/evidence/kernel.log ../skolem/evidence/audit.log ../skolem/evidence/ordered.tsv ../tail/src/IUActualRelativeInterpretedTail.lean ../tail/out/IUActualRelativeInterpretedTail.olean ../tail/SHA256SUMS ../tail/evidence/strict.log ../tail/evidence/kernel.log ../tail/evidence/audit.log ../tail/evidence/ordered.tsv ../interpreted/src/IUActualRelativeInterpretedCut.lean ../interpreted/out/IUActualRelativeInterpretedCut.olean ../interpreted/SHA256SUMS ../interpreted/evidence/strict.log ../interpreted/evidence/kernel.log ../interpreted/evidence/audit.log ../interpreted/evidence/ordered.tsv ../class/src/IUActualRelativePredicateClass.lean ../class/out/IUActualRelativePredicateClass.olean ../class/SHA256SUMS ../class/evidence/strict.log ../class/evidence/kernel.log ../class/evidence/audit.log ../class/evidence/ordered.tsv ../pHistory/src/IUActualRelativePredicateHistory.lean ../pHistory/out/IUActualRelativePredicateHistory.olean ../pHistory/SHA256SUMS ../pHistory/evidence/strict.log ../pHistory/evidence/kernel.log ../pHistory/evidence/audit.log ../pHistory/evidence/ordered.tsv ../family/src/IUActualRelativeDefFamily.lean ../family/out/IUActualRelativeDefFamily.olean ../family/SHA256SUMS ../family/evidence/strict.log ../family/evidence/kernel.log ../family/evidence/audit.log ../family/evidence/ordered.tsv ../history/src/IUActualRelativeBoundedHistory.lean ../history/out/IUActualRelativeBoundedHistory.olean ../history/SHA256SUMS ../param/src/IUActualRelativePredicateTruth.lean ../param/out/IUActualRelativePredicateTruth.olean ../param/SHA256SUMS ../param/evidence/strict.log ../param/evidence/kernel.log ../param/evidence/audit.log ../param/evidence/ordered.tsv ../dual/src/IUActualRelativeTwoTracks.lean ../dual/out/IUActualRelativeTwoTracks.olean ../dual/SHA256SUMS ../dual/evidence/strict.log ../dual/evidence/kernel.log ../dual/evidence/audit.log ../dual/evidence/ordered.tsv ../width/src/IUActualRelativeTrackWidth.lean ../width/out/IUActualRelativeTrackWidth.olean ../width/SHA256SUMS ../width/evidence/ordered.tsv ../width/evidence/strict.log ../width/evidence/kernel.log ../width/evidence/audit.log ../addresses/src/IUActualRelativeAddressTrack.lean ../addresses/out/IUActualRelativeAddressTrack.olean ../addresses/SHA256SUMS ../addresses/evidence/ordered.tsv ../addresses/evidence/strict.log ../addresses/evidence/kernel.log ../addresses/evidence/audit.log ../multiplication/src/IUActualRelativeOrdinalMultiplication.lean ../multiplication/out/IUActualRelativeOrdinalMultiplication.olean ../multiplication/SHA256SUMS ../multiplication/evidence/ordered.tsv ../multiplication/evidence/strict.log ../multiplication/evidence/kernel.log ../multiplication/evidence/audit.log ../addition/src/IUActualRelativeOrdinalAddition.lean ../addition/out/IUActualRelativeOrdinalAddition.olean ../addition/SHA256SUMS ../addition/evidence/ordered.tsv ../addition/evidence/strict.log ../addition/evidence/kernel.log ../addition/evidence/audit.log ../orders/src/IUActualRelativeLevelGraph.lean ../orders/out/IUActualRelativeLevelGraph.olean ../orders/src/IUActualRelativeCoherentOrder.lean ../orders/out/IUActualRelativeCoherentOrder.olean ../public/IUActualIndiscernibleRelativeHulls.lean ../provider/IUActualIndiscernibleRelativeHulls.olean ../inside/provider/IUActualIndiscernibleInternalTests.lean ../inside/provider/IUActualIndiscernibleInternalTests.olean preflight.py evidence/preflight.log
}
{
  checked python3 -B preflight.py
  checked lean --version
  checked sha256sum original-workspace/proof/lean/bin/lean original-workspace/proof/lean/bin/leanchecker original-workspace/proof/lean/bin/leanc original-workspace/proof/mathlib/lean-toolchain
} >evidence/preflight.log 2>&1
{
  echo "Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679"
  checked lean --version
  echo "LEAN_PATH=$LEAN_PATH"
  checked wc -lc "src/$N.lean"
  checked git hash-object "src/$N.lean"
  bind_inputs
  checked lean --deps "src/$N.lean"
  checked lean "${opts[@]}" -R src -o "out/$N.olean" -i "out/$N.ilean" -c "out/$N.c" "src/$N.lean"
  checked leanc -c "out/$N.c" -o "out/$N.o"
  checked sha256sum "out/$N.olean" "out/$N.ilean" "out/$N.c" "out/$N.o"
} >evidence/strict.log 2>&1
{
  bind_inputs
  checked sha256sum "out/$N.olean" evidence/strict.log
  checked leanchecker --verbose "$N"
} >evidence/kernel.log 2>&1
{
  bind_inputs
  checked sha256sum "out/$N.olean" evidence/audit.lean evidence/kernel.log
  checked lean "${opts[@]}" evidence/audit.lean
} >evidence/audit.log 2>&1
for r in preflight strict kernel audit; do echo "$r"; tail -1 "evidence/$r.log"; done
