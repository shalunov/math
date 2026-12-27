set -eu
source ./env.sh
for m in "$@"; do
 { echo "leanchecker --verbose $m"
   leanchecker --verbose "$m"
   echo "exit 0"
 } > "../receipts/$m.kernel.log" 2>&1
 grep -F "replaying $m" "../receipts/$m.kernel.log"
done
