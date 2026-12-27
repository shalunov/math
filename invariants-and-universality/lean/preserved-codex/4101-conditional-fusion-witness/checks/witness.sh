#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH=original-build/bin:$PATH
export LEAN_PATH=$PWD/obj:original-workspace/IU4101-relative/obj:original-workspace/IU4101/obj:original-workspace/IU4101-new/obj
flags=(-t 0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
mods=(Witness)
lean --version > checks/witness-lean.version
grep -q '4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' checks/witness-lean.version
sha256sum "$(command -v lean)" "$(command -v leanchecker)" "$(command -v leanchecker-paranoid)" > checks/witness-executables.sha256
sha256sum src/IU4101FusionWitness.lean > checks/witness-source.sha256
printf 'check\texit\tcommand\n' > checks/witness-exits.tsv
check_named () {
  local check="$1" code=0
  shift
  "$@" > "checks/$check.log" 2>&1 || code=$?
  printf '%s\t%s\t%s\n' "$check" "$code" "$*" >>checks/witness-exits.tsv
  if [ "$code" != 0 ]; then tail -25 "checks/$check.log"; exit "$code"; fi
}
for mod in "${mods[@]}"; do
  name=IU4101Fusion$mod
  check_named strict-$mod lean "${flags[@]}" -R src -o obj/$name.olean src/$name.lean
done
sha256sum obj/IU4101FusionWitness.olean > checks/witness-objects.sha256
check_named witness-fresh leanchecker -v --fresh IU4101FusionWitness &
pid=$!
for mod in "${mods[@]}"; do
  check_named kernel-$mod leanchecker -v IU4101Fusion$mod
done
for mod in "${mods[@]}"; do
  check_named paranoid-$mod leanchecker-paranoid -v IU4101Fusion$mod
done
check_named witness-axioms lean "${flags[@]}" -R checks checks/WitnessAxioms.lean
wait "$pid"
sha256sum --quiet -c checks/witness-source.sha256
sha256sum --quiet -c checks/witness-objects.sha256
cat checks/witness-exits.tsv
