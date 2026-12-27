#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
export PATH=original-build/bin:$PATH
export LEAN_PATH=$PWD/obj:original-workspace/IU4101/obj:original-workspace/IU4101-new/obj
lean --version | tee checks/lean.version
grep -q '4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' checks/lean.version
flags=(-t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
name=IU4101ActualRelative
run_named () {
  local file="$1"
  shift
  local ret=0
  "$@" > "checks/$file.log" 2>&1 || ret=$?
  printf '%s\t%s\t%s\n' "$file" "$ret" "$*" >>checks/exits.tsv
  if [ "$ret" != 0 ]; then tail -24 "checks/$file.log"; exit "$ret"; fi
}
printf 'receipt\texit\tcommand\n' >checks/exits.tsv
run_named types lean "${flags[@]}" -R checks checks/Types.lean
run_named strict lean "${flags[@]}" -R src -o "obj/$name.olean" "src/$name.lean"
run_named axioms lean "${flags[@]}" -R checks checks/Axioms.lean
run_named kernel leanchecker -v "$name"
run_named paranoid leanchecker-paranoid -v "$name"
cat checks/exits.tsv
