#!/usr/bin/env bash
set -euo pipefail
unset LEAN_PATH
export LEAN_NUM_THREADS=1
out=$(realpath "$1")
set -x
date -u
lean --version
sha256sum axiom-check.sh AxiomInventory.lean inputs.sha256 "$out.objects"
sha256sum --quiet --check inputs.sha256
sha256sum --quiet --check "$out.objects"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean --trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false AxiomInventory.lean
sha256sum --quiet --check "$out.objects"
sha256sum --quiet --check inputs.sha256
date -u
