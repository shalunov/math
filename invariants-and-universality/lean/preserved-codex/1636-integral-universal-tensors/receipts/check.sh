#!/bin/bash
set -o pipefail
cd @ORIGINAL_WORKSPACE_ROOT@/integral
. ./env
mod=$1
cd src
lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ../objects/$mod.olean $mod.lean 2>&1|tee ../logs/$mod.log
