#!/usr/bin/env bash
# Run at the handoff root with exact dependencies already on LEAN_PATH.
# No dependency modules are built by this script.
set -euo pipefail
export LEAN_NUM_THREADS=1
out="${1:?supply a fresh output directory}"
mkdir "$out"
out="$(realpath "$out")"
mkdir "$out/obj"
export LEAN_PATH="$out/obj:$LEAN_PATH"
modules=(IU234RankSlice IU234ClipStep IU234Nested IU234ResidueCount IU234DensityIdeal IU234Rows IU234Witness IU234Graph IU234Whole)
flags=(-j1 --trust=0 -DwarningAsError=true -DautoImplicit=false)
lean --version
sha256sum -c changed.sha256
for mod in "${modules[@]}"; do
  (
    echo "source-bound compiler $mod"
    lean --version
    sha256sum "src/$mod.lean"
    echo "lean ${flags[*]} -R src -o obj/$mod.olean src/$mod.lean"
    lean "${flags[@]}" -R src -o "$out/obj/$mod.olean" "src/$mod.lean"
    (cd "$out"; sha256sum "obj/$mod.olean")
    echo "PASS compiler $mod"
  ) > "$out/$mod.compiler.log" 2>&1
  echo "compiled $mod"
done
for mod in "${modules[@]}"; do
  (
    echo "named kernel $mod"
    sha256sum "src/$mod.lean"
    (cd "$out"; sha256sum "obj/$mod.olean")
    echo "leanchecker -v $mod"
    leanchecker -v "$mod"
    echo "PASS kernel $mod"
  ) > "$out/$mod.kernel.log" 2>&1
  test "$(grep -c '^replaying ' "$out/$mod.kernel.log")" = 1
  grep -Fx "replaying $mod" "$out/$mod.kernel.log"
done
for report in Heads Axioms; do
  (
    sha256sum "checks/$report.lean"
    (cd "$out"; sha256sum obj/*.olean)
    echo "lean ${flags[*]} checks/$report.lean"
    lean "${flags[@]}" "checks/$report.lean"
    echo "PASS $report"
  ) > "$out/$report.log" 2>&1
  echo "approved $report"
done
python3 - "$out/Axioms.log" <<'PY'
import sys,re
text=open(sys.argv[1]).read()
expected=[s.split()[-1] for s in open("checks/Axioms.lean") if s.startswith("#print axioms")]
permitted={'propext','Classical.choice','Quot.sound'}
for n in expected:
    m=re.search(re.escape("'"+n+"' ")+r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
    assert m,n
    if m[1]: assert set(re.split(r",\s*",m[1]))<=permitted,(n,m[1])
print("All",len(expected),"named declarations within standard axioms")
PY
sha256sum -c changed.sha256
echo "PASS changed only"
