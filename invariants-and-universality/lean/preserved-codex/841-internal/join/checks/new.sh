#!/bin/bash
set -eu
export LEAN_PATH="$PWD/strict:$PWD/build:$PWD/../audit/strict:$(cat ../path)"
flags=(--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean --version
echo "lean ${flags[*]} $*"
lean "${flags[@]}" "$@"
echo "exit 0"
