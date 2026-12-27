set -euo pipefail
source original-workspace/termwf/moving/env.sh
m="$1"
shift
runfunction(){
  printf '$'
  printf ' %q' "$@"
  printf '\n'
  local result=0
  "$@" || result=$?
  printf '[exit %d]\n' "$result"
  return "$result"
}
mkdir "receipts/$m"
r="receipts/$m"
sha256sum "$m.lean" >"$r/source.sha256"
{
  runfunction lean --version
  runfunction sha256sum "$(command -v lean)" "$(command -v leanchecker)"
  runfunction sha256sum -c "$r/source.sha256"
  runfunction git hash-object "$m.lean"
  runfunction wc -lc "$m.lean"
  runfunction sha256sum receipts/preflight.log receipts/providers.log tail-pins.tsv
  runfunction lean --deps "$m.lean"
  runfunction lean "${opt[@]}" -o "out/$m.olean" "$m.lean"
  runfunction sha256sum -c "$r/source.sha256"
  export LEAN_PATH="$PWD/fresh:${LEAN_PATH#*:}"
  runfunction lean --deps "$m.lean"
  runfunction lean "${opt[@]}" -o "fresh/$m.olean" "$m.lean"
  runfunction cmp "out/$m.olean" "fresh/$m.olean"
  runfunction sha256sum "$m.lean" "out/$m.olean" "fresh/$m.olean"
} > "$r/strict.log" 2>&1
{
  runfunction sha256sum -c "$r/source.sha256"
  runfunction sha256sum "$m.lean" "fresh/$m.olean"
  echo "First LEAN_PATH directory: ${LEAN_PATH%%:*}"
  runfunction leanchecker --verbose "$m"
  runfunction sha256sum "$m.lean" "fresh/$m.olean"
} > "$r/kernel.log" 2>&1
{
  echo "import $m"
  echo 'set_option pp.deepTerms true'
  echo 'set_option pp.proofs true'
  echo 'set_option pp.maxSteps 1000000'
  for n in "$@"; do echo "#check $n"; echo "#print axioms $n"; done
} > "$r/audit.in"
{
  runfunction sha256sum -c "$r/source.sha256"
  runfunction sha256sum "$m.lean" "fresh/$m.olean" "$r/audit.in"
  runfunction lean --deps "$r/audit.in"
  echo "Reading $r/audit.in"
  runfunction lean "${opt[@]}" --stdin <"$r/audit.in"
  runfunction sha256sum "$m.lean" "fresh/$m.olean" "$r/audit.in"
} > "$r/audit.log" 2>&1
grep 'depends on axioms' "$r/audit.log"
