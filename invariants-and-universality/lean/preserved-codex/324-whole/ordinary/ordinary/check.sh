#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Supply pinned Lean, Mathlib and retained nominal objects}"
mkdir -p receipt build
export LEAN_PATH="$PWD/build:$LEAN_PATH"
cd src
test "$(lean -V)" = 4.35.0
flags=(--trust=0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
(
  set -x
  lean --version
  sha256sum IU324Ordinary.lean
  lean "${flags[@]}" -o ../build/IU324Ordinary.olean IU324Ordinary.lean
  sha256sum ../build/IU324Ordinary.olean
  echo 'strict exit 0'
) > ../receipt/strict.log 2>&1
(
  set -x
  sha256sum IU324Ordinary.lean ../build/IU324Ordinary.olean
  leanchecker -v IU324Ordinary
  echo 'kernel exit 0'
) > ../receipt/kernel.log 2>&1
(
  set -x
  sha256sum IU324Ordinary.lean ../build/IU324Ordinary.olean AuditOrdinary.lean
  lean "${flags[@]}" AuditOrdinary.lean
  echo 'axioms exit 0'
) > ../receipt/axioms.log 2>&1
(
  set -x
  sha256sum IU324Ordinary.lean ../build/IU324Ordinary.olean ExpandOrdinary.lean
  lean "${flags[@]}" ExpandOrdinary.lean
  echo 'expanded exit 0'
) > ../receipt/expanded.log 2>&1
(
  set -x
  sha256sum Environment.lean ../build/IU324Ordinary.olean
  lean "${flags[@]}" --run Environment.lean > ../receipt/environment.tsv
  echo 'environment exit 0'
) > ../receipt/environment.log 2>&1
