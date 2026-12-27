set -eu
source ./env.sh
while read -r m; do
 (set -x; lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" && echo 'exit 0') > "../receipts/$m.strict.log" 2>&1 || { cat "../receipts/$m.strict.log"; exit 1; }
 echo "$m ok"
done < ../inputs/order
