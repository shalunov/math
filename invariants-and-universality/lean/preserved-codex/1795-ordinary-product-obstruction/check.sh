set -eu
root=$1
shift
source ./env.sh
for m in "$@"; do
 cp "../$root/$m.lean" "$m.lean"
 (set -x; lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" && echo 'exit 0') > "../receipts/$m.strict.log" 2>&1 || { cat "../receipts/$m.strict.log"; exit 1; }
 tail -1 "../receipts/$m.strict.log"
done
