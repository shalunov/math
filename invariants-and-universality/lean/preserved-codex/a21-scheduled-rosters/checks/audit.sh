#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/verified:$PROVIDERS" LEAN_NUM_THREADS=2
sha256sum -c --quiet source.sha256
sha256sum -c --quiet objects.sha256
sha256sum -c --quiet frozen.sha256
mapfile -t names < checks/order
case "$1" in
named)
  lean --version
  sha256sum source.sha256 objects.sha256 checks/order frozen.sha256 checks/NamedReplay.lean
  echo 'lean --trust=0 -j2 -DwarningAsError=true --run checks/NamedReplay.lean [checks/order]'
  lean --trust=0 -j2 -DwarningAsError=true --run checks/NamedReplay.lean "${names[@]}"
  echo 'PASS named kernel replay exit 0';;
axioms)
  lean --version
  sha256sum source.sha256 objects.sha256 checks/order frozen.sha256 checks/Axioms.lean
  echo 'lean --trust=0 -j2 -DwarningAsError=true checks/Axioms.lean'
  lean --trust=0 -j2 -DwarningAsError=true checks/Axioms.lean
  echo 'PASS axiom reports exit 0';;
providers)
  lean --trust=0 -j2 -DwarningAsError=true --run checks/Providers.lean;;
*) exit 2;;
esac
