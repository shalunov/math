set -eu
source env.sh
function logged_command() {
 local label=$1 wd=$2 rc=0
 shift 2
 (cd "$wd" && "$@") > "receipts/$label.log" 2>&1 || rc=$?
 echo "$rc" > "receipts/$label.exit"
 printf '%s\t%s\t%s\t%s\n' "$wd" "$*" "$rc" "$label.log" > "receipts/$label.command"
 tail -10 "receipts/$label.log"
 return "$rc"
}
case "$1" in
compile)
 for m in IU322InternalAD IU322Whole; do
  logged_command "$m" . lean --trust=0 -j1 -DwarningAsError=true -o "build/$m.olean" "$m.lean"
 done
 ;;
kernel)
 logged_command kernel build lean --trust=0 -j1 --run ../audit/StrictReplay354.lean ../receipts/base.txt ../receipts/targets.txt
 logged_command internal-empty . lean --trust=0 -j1 -DwarningAsError=true --run audit/Empty.lean receipts/internal.txt
 ;;
stock)
 logged_command stock . leanchecker -v IU322InternalAD IU322Whole
 ;;
inspect)
 logged_command axioms . lean --trust=0 -j1 -DwarningAsError=true --stdin < receipts/inspect.stdin
 ;;
esac
