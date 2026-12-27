set -euo pipefail
set -eo pipefail; umask 077; export PATH=original-workspace/proof/lean/bin:$PATH; export ROOT=original-workspace/public-relative-schemas; export ML=original-workspace/proof/mathlib; cd "$ROOT"; export LEAN_PATH="$ROOT/orders/out:$ROOT/history/out:$ROOT/inside/out:$ROOT/inside/provider:$ROOT/obj:$ROOT/provider:$ROOT/stock:$ML/.lake/build/lib/lean:$(printf '%s:' "$ML"/.lake/packages/*/.lake/build/lib/lean)original-workspace/proof/lean/lib/lean"; opts=(-t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false -DwarningAsError=true -DmaxSynthPendingDepth=3); 
cd orders
N=$1
shift
test ! -e out/"$N".olean
test ! -e evidence/"$N.kernel.log"
if [ "$N" = IUActualRelativeLevelGraph ]; then
  provider=../history
  parentmod=IUActualRelativeBoundedHistory
else
  provider=.
  parentmod=$(head -1 "src/$N.lean"|cut -d' ' -f2)
fi
checked() {
  printf '$ %s\n' "$*"
  local status=0
  "$@" || status=$?
  echo "exit $status"
  return "$status"
}
bind_inputs() {
  checked sha256sum src/"$N".lean "$provider/src/$parentmod.lean" "$provider/out/$parentmod.olean" ../history/evidence/ordered.tsv ../history/SHA256SUMS evidence/providers.json
}
python3 - "$N" "$@" <<'PY'
import sys,re
from pathlib import Path
n=sys.argv[1]
ns=[]
names=[]
for l in Path(f'src/{n}.lean').read_text().splitlines():
 if l.startswith('namespace '):ns.append(l.split()[1])
 if l.startswith('end ') and ns and ns[-1]==l.split()[1]:ns.pop()
 m=re.match(r'^(?:theorem|def|abbrev|structure|lemma) ([\w.]+)',l)
 if m:names.append('.'.join(ns+[m[1]]))
assert names
out=f'import {n}\nset_option pp.universes true\n'
for name in names:out+=f'#check @{name}\n#print axioms {name}\n'
for ep in sys.argv[2:]:
 name,=[x for x in names if x.endswith('.'+ep)]
 out+=f'#print {name}\n'
Path(f'evidence/{n}.audit.lean').write_text(out)
PY
{
  echo "Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679"
  checked lean --version
  echo "LEAN_PATH=$LEAN_PATH"
  checked wc -lc src/"$N".lean
  checked git hash-object src/"$N".lean
  bind_inputs
  checked lean --deps src/"$N".lean
  checked lean "${opts[@]}" -R src -o "out/$N.olean" -i "out/$N.ilean" -c "out/$N.c" "src/$N.lean"
  checked leanc -c "out/$N.c" -o "out/$N.o"
  checked sha256sum "out/$N.olean" "out/$N.o"
} >evidence/"$N.strict.log" 2>&1
{
  bind_inputs
  checked sha256sum "out/$N.olean" evidence/"$N.strict.log"
  checked leanchecker --verbose "$N"
} >evidence/"$N.kernel.log" 2>&1
{
  bind_inputs
  checked sha256sum "out/$N.olean" evidence/"$N.audit.lean" evidence/"$N.kernel.log"
  checked lean "${opts[@]}" evidence/"$N.audit.lean"
} >evidence/"$N.audit.log" 2>&1
python3 validate.py "$N"

