#!/usr/bin/env bash
# Run in the build root, with LEAN_PATH set, after staging public dependencies.
set -euo pipefail
mkdir -p obj/PFJ logs
cd pfj
for mod in "$@"; do
  echo "Checking PFJ.$mod"
  lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "../obj/PFJ/$mod.olean" "PFJ/$mod.lean" 2>&1 | tee "../logs/PFJ.$mod.log"
done
