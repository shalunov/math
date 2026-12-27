#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set the frozen dependency path}"
mkdir -p receipt build
export LEAN_PATH="$PWD/build:$LEAN_PATH"
cd src
test "$(lean -V)" = 4.35.0
flags=(--trust=0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for module in "$@"; do
  echo "Checking $module"
  (
    set -x
    lean --version
    sha256sum "$module.lean"
    lean "${flags[@]}" -o "../build/$module.olean" "$module.lean"
    sha256sum "../build/$module.olean"
    echo 'strict exit 0'
  ) > "../receipt/$module-strict.log" 2>&1
  (
    set -x
    sha256sum "$module.lean" "../build/$module.olean"
    leanchecker -v "$module"
    echo 'kernel exit 0'
  ) > "../receipt/$module-kernel.log" 2>&1
  (
    set -x
    sha256sum "$module.lean" "../build/$module.olean" "${module}Audit.lean"
    lean "${flags[@]}" "${module}Audit.lean"
    echo 'axioms exit 0'
  ) > "../receipt/$module-axioms.log" 2>&1
done
