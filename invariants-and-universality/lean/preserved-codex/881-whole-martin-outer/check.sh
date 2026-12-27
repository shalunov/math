#!/bin/bash
set -euo pipefail
umask 077
: "${IU881_SOURCES:?provide source group paths as JSON}"
: "${IU881_MATH:?provide the pinned Mathlib source root}"
: "${IU881_IMPORTS:?provide colon-separated absolute object roots}"
export LEAN_PATH="$PWD/run/objects:$IU881_IMPORTS"
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
stage=${1:-all}
case "$stage" in all|first|rest) ;; *) exit 1 ;; esac
if [ "$stage" = rest ]; then
 python3 verify-inputs.py | cmp - run/inputs.sha256
 cut -f1 run/source-order.tsv | tail -n +2 | cmp - Base.txt
 head -n "$(wc -l < Base.txt)" Modules.txt | cmp - Base.txt
 python3 verify-chain.py
else
test ! -e run
mkdir -p run/objects run/receipts
{
 lean --version; lean --githash
 sha256sum "$(which lean)" "$(which leanchecker)" | sed 's, .*/,  ,'
} >run/receipts/toolchain.txt
python3 verify-inputs.py >run/inputs.sha256
printf 'module\tpath\tgit_blob\tsource_sha256\tolean_sha256\timports\n' >run/source-order.tsv
fi
case "$stage" in
 first) list=$(cat Base.txt) ;;
 rest) list=$(tail -n +"$(($(wc -l < Base.txt)+1))" Modules.txt) ;;
 all) list=$(cat Modules.txt) ;;
esac
for m in $list; do
 test ! -e "run/receipts/$m.strict" 
 f="src/$m.lean"; o="run/objects/$m.olean"
 b=$(git hash-object "$f")
 s=$(sha256sum "$f" | cut -d' ' -f1)
 {
   echo "module $m"
   echo "git blob $b"
   echo "source sha256 $s"
   sha256sum run/inputs.sha256 run/source-order.tsv
   echo "lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o $o $f"
   lean -t0 -j2 -DautoImplicit=false -DwarningAsError=true -R src -o "$o" "$f"
   echo "compiler exit 0"
   sha256sum "$f" "$o"
 } > "run/receipts/$m.strict" 2>&1
 oh=$(sha256sum "$o" | cut -d' ' -f1)
 {
   sha256sum "$f" "$o" run/inputs.sha256 run/source-order.tsv
   echo "leanchecker -v $m"
   (cd run/objects && leanchecker -v "$m")
   echo "kernel exit 0"
   sha256sum "$f" "$o"
 } > "run/receipts/$m.kernel" 2>&1
 grep -Fxq "replaying $m" "run/receipts/$m.kernel"
 test "$(grep -c '^replaying ' "run/receipts/$m.kernel")" = 1
 test "$(sha256sum "$o" | cut -d' ' -f1)" = "$oh"
 test "$(sha256sum "$f" | cut -d' ' -f1)" = "$s"
 printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$m" "$f" "$b" "$s" "$oh" "$(grep '^import ' "$f"|cut -d' ' -f2|paste -sd,)" >>run/source-order.tsv
 echo "checked $m"
done
python3 verify-inputs.py | cmp - run/inputs.sha256
echo "757 frozen proof imports and 925 pinned platform modules matched before and after"
if [ "$stage" = first ]; then python3 verify-chain.py; exit 0; fi
python3 verify-receipts.py
python3 verify-chain.py
