set -eu
root=$1
module=$2
source ./env.sh
cp "../$root/$module.lean" .
(set -x; lean -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$module.olean" "$module.lean" && echo "exit 0") > "../receipts/$module.strict.log" 2>&1 || { head -32 "../receipts/$module.strict.log"; exit 1; }
{ echo "leanchecker --verbose $module"; leanchecker --verbose "$module"; echo 'exit 0'; } > "../receipts/$module.kernel.log" 2>&1
grep -F "replaying $module" "../receipts/$module.kernel.log"
sha256sum "../$root/$module.lean" "$module.olean"
