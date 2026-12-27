set -euo pipefail
set -eo pipefail; umask 077; export PATH=original-workspace/proof/lean/bin:$PATH; export ROOT=original-workspace/public-relative-schemas; export ML=original-workspace/proof/mathlib; cd "$ROOT"; export LEAN_PATH="$ROOT/obj:$ROOT/provider:$ROOT/stock:$ML/.lake/build/lib/lean:$(printf '%s:' "$ML"/.lake/packages/*/.lake/build/lib/lean)original-workspace/proof/lean/lib/lean"; export LEAN_PATH="$ROOT/inside/out:$ROOT/inside/provider:$LEAN_PATH"; export N=IUActualRelativeInternalDef; export I=IUActualIndiscernibleInternalTests; opts=(-t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true -DmaxSynthPendingDepth=3); export N=IUActualRelativeBoundedHistory; export LEAN_PATH="$ROOT/history/out:$LEAN_PATH"; 
cd history
test ! -e out/"$N".olean
test ! -e evidence/kernel.log
checked() {
  printf '$ %s\n' "$*"
  local status=0
  "$@" || status=$?
  echo "exit $status"
  return "$status"
}
bind_inputs() {
  checked sha256sum src/"$N".lean ../inside/src/IUActualRelativeInternalDef.lean ../inside/out/IUActualRelativeInternalDef.olean ../inside/evidence/ordered.tsv ../inside/SHA256SUMS evidence/preflight
}
{
  echo "Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679"
  checked lean --version
  echo "LEAN_PATH=$LEAN_PATH"
  checked wc -lc src/"$N".lean
  checked git hash-object src/"$N".lean
  bind_inputs
  checked lean --deps src/"$N".lean
  checked lean "${opts[@]}" -R src -o "out/$N.olean" -i "out/$N.ilean" -c "out/$N.c" "src/$N.lean"
  checked leanc -c "out/$N.c" -o "out/$N.o"
  checked sha256sum "out/$N.olean" "out/$N.o"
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
tail -n 3 evidence/kernel.log
tail -n 1 evidence/audit.log
