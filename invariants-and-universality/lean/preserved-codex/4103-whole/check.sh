#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/obj:$PWD/../IU4103Proof:$PWD/../IU4103NativeJoin/obj"
flags=(-j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
mkdir -p logs obj
lean --version
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
for m in IU4103SimultaneousAttainment IU4103SimultaneousAttainmentAudit; do
  s=src/$m.lean
  o=obj/$m.olean
  sha256sum "$s"
  echo "lean ${flags[*]} --root=src -o $o $s"
  lean "${flags[@]}" --root=src -o "$o" "$s" > "logs/$m.strict.log" 2>&1 || { tail -40 "logs/$m.strict.log"; exit 1; }
  echo "strict exit 0 $m"
  sha256sum "$o"
  echo "leanchecker --verbose $m"
  leanchecker --verbose "$m" > "logs/$m.kernel.log" 2>&1 || { tail -20 "logs/$m.kernel.log"; exit 1; }
  grep -Fx "replaying $m" "logs/$m.kernel.log"
  echo "kernel exit 0 $m"
done
echo "lean ${flags[*]} --stdin < Fresh.lean"
lean "${flags[@]}" --stdin < Fresh.lean > logs/fresh.log 2>&1
echo 'fresh import exit 0'
