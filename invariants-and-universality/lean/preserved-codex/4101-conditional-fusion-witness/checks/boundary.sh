#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=original-build/bin:$PATH
export LEAN_PATH=$PWD/obj:original-workspace/IU4101-relative/obj:original-workspace/IU4101/obj:original-workspace/IU4101-new/obj
flags=(-t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
mods=(Boundary)
lean --version > checks/bound-lean.version
grep -q '4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' checks/bound-lean.version
sha256sum "$(command -v lean)" "$(command -v leanchecker)" "$(command -v leanchecker-paranoid)" > checks/bound-executables.sha256
sha256sum src/IU4101FusionBoundary.lean > checks/bound-source.sha256
printf 'check\texit\tcommand\n' > checks/bound-exits.tsv
check_named () {
  local check="$1" code=0
  shift
  "$@" > "checks/$check.log" 2>&1 || code=$?
  printf '%s\t%s\t%s\n' "$check" "$code" "$*" >>checks/bound-exits.tsv
  if [ "$code" != 0 ]; then tail -25 "checks/$check.log"; exit "$code"; fi
}
for mod in "${mods[@]}"; do
  name=IU4101Fusion$mod
  check_named strict-$mod lean "${flags[@]}" -R src -o obj/$name.olean src/$name.lean
done
sha256sum obj/IU4101FusionBoundary.olean > checks/bound-objects.sha256
check_named bound-fresh leanchecker -v --fresh IU4101FusionBoundary &
pid=$!
for mod in "${mods[@]}"; do
  check_named kernel-$mod leanchecker -v IU4101Fusion$mod
done
for mod in "${mods[@]}"; do
  check_named paranoid-$mod leanchecker-paranoid -v IU4101Fusion$mod
done
check_named bound-axioms lean "${flags[@]}" -R checks checks/BoundAxioms.lean
wait "$pid"
sha256sum --quiet -c checks/bound-source.sha256
sha256sum --quiet -c checks/bound-objects.sha256
cat checks/bound-exits.tsv
