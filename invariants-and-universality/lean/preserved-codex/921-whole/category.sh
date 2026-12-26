set -eu
source env.sh
for dir in lib911 lib; do
  export LEAN_PATH="$PWD/$dir:$(cat receipts/stock-path)"
  echo "LEAN_PATH=$LEAN_PATH lean ${opts[*]} receipts/category.lean" > receipts/category-$dir.cmd
  rc=0
  lean "${opts[@]}" receipts/category.lean > receipts/category-$dir.log 2>&1 || rc=$?
  echo "$rc" > receipts/category-$dir.exit
  if [ "$rc" -ne 0 ]; then head -c 800 receipts/category-$dir.log; exit "$rc"; fi
done
cmp receipts/category-lib{,911}.log
sha256sum receipts/category-lib{,911}.log
