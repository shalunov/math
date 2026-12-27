#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/obj:$PWD/../IU4103Proof"
flags=(-j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
mkdir -p obj logs
sha256sum -c new-source.sha256
while IFS= read -r m; do
  {
    lean --version
    sha256sum "src/$m.lean"
    echo "lean ${flags[*]} -R src -o obj/$m.olean src/$m.lean"
    lean "${flags[@]}" -R src -o "obj/$m.olean" "src/$m.lean"
    sha256sum "obj/$m.olean"
    echo "$m strict exit 0"
  } > "logs/$m.strict.log" 2>&1
  {
    sha256sum "src/$m.lean" "obj/$m.olean"
    echo "leanchecker -v $m"
    leanchecker -v "$m"
    echo "$m kernel exit 0"
  } > "logs/$m.kernel.log" 2>&1
  echo "$m strict and kernel OK"
done < new-modules.txt
{
  echo "lean ${flags[*]} --stdin"
  printf '%s\n' 'import IU4103NativeChecks' '#check IU4103.simultaneousOrdinalAttainment' '#check IU4103.PrefixProgram.restrictedUpper' '#check IU4103.PrefixProgram.programUpper' '#check IU4103.simultaneousPrefixProgram' '#check IU4103.simultaneousOfNativePrefix' | lean "${flags[@]}" --stdin
  echo 'fresh import exit 0'
} > logs/fresh-import.log 2>&1
python3 audit.py | tee logs/results.txt
