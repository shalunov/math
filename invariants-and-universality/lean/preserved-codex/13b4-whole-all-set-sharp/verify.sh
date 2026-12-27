source env.sh
N="$1"
dir=evidence/$N
mkdir "$dir"
test ! -e "out/$N.olean"
checked() {
  printf '$ %s\n' "$*"
  local status=0
  "$@" || status=$?
  printf 'exit %s\n' "$status"
  return "$status"
}
bind_inputs() {
  checked sha256sum "src/$N.lean" ../template/src/*.lean ../template/out/*.olean ../template/SHA256SUMS ../template/evidence/{strict.log,kernel.log,audit.log,ordered.tsv} "$dir/preflight.log"
  for i in $(awk '/^import / {print $2}' src/$N.lean);do
    if [[ $i != IUActualRelativeCutTemplate ]]; then
      checked sha256sum src/$i.lean out/$i.olean evidence/$i/{strict.log,kernel.log,audit.log}
    fi
  done
}
{
  (cd ../template;checked sha256sum --quiet -c SHA256SUMS;checked python3 -B preflight.py)
  checked lean --version
  checked sha256sum @ORIGINAL_BUILD_ROOT@/proof/lean/bin/{lean,leanchecker,leanc} @ORIGINAL_BUILD_ROOT@/proof/mathlib/lean-toolchain
} >"$dir/preflight.log" 2>&1
{
  echo "Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679"
  checked lean --version
  echo "LEAN_PATH=$LEAN_PATH"
  checked wc -lc "src/$N.lean"
  checked git hash-object "src/$N.lean"
  bind_inputs
  checked lean --deps "src/$N.lean"
  checked lean "${opts[@]}" -R src -o "out/$N.olean" -i "out/$N.ilean" -c "out/$N.c" "src/$N.lean"
  checked leanc -c "out/$N.c" -o "out/$N.o"
  checked sha256sum "out/$N.olean" "out/$N.ilean" "out/$N.c" "out/$N.o"
} >"$dir/strict.log" 2>&1
{
  bind_inputs
  checked sha256sum "out/$N.olean" "$dir/strict.log"
  checked leanchecker --verbose "$N"
} >"$dir/kernel.log" 2>&1
python3 -B audit.py "$N"
{
  bind_inputs
  checked sha256sum "out/$N.olean" "$dir/audit.lean" "$dir/kernel.log"
  checked lean "${opts[@]}" "$dir/audit.lean"
} >"$dir/audit.log" 2>&1
for r in preflight strict kernel audit;do echo "$r";tail -1 "$dir/$r.log";done
