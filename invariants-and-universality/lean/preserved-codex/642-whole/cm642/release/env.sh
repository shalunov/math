set -eu -o pipefail
W=/workspace
cd "$W/cm642/release/src"
export PATH="$W/stock/bin:$PATH" LEAN_NUM_THREADS=1
export LEAN_PATH="$W/cm642/release/obj:$W/assembly482/obj:$W/join/obj:$W/G12/obj:$W/G13/obj:$W/G13/prereq:$W/accepted:$W/lane/obj:$(cat "$W/mathlibpath")"
flags=(--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
