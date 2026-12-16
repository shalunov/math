#!/usr/bin/env bash
# Run from an unpacked project with the pinned Mathlib cache available.
# Optional DLP_PACKAGES points at an existing Lake packages directory.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
packages="$(realpath "${DLP_PACKAGES:-.lake/packages}")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp"/{challenge,solution,audit}
cp Challenge.lean "$tmp/challenge"
cp Solution.lean "$tmp/solution"
cp Audit.lean "$tmp/audit"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
sha256sum Challenge.lean Solution.lean Audit.lean lean-toolchain lakefile.toml lake-manifest.json
version="$(lean --version)"
echo "$version"
lake --version
echo "$version" | grep -q 'version 4.35.0,.*eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
python3 - "$packages" <<'PY'
import json, pathlib, re, subprocess, sys
p = pathlib.Path(sys.argv[1])
for dep in json.load(open("lake-manifest.json"))["packages"]:
    name = dep["name"]
    rev = subprocess.check_output(["git","-C",str(p/name),"rev-parse","HEAD"],text=True).strip()
    if rev != dep["rev"]: sys.exit("revision mismatch for "+name)
    print(name,rev)
for f in ["Challenge.lean","Solution.lean","Audit.lean"]:
    s = pathlib.Path(f).read_text()
    hits = re.findall(r'\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|run_tac|run_cmd|elab|macro|extern|opaque)\b',s)
    if hits: sys.exit(f+" forbidden tokens "+str(hits))
    imports = re.findall(r"^(?:public )?import\s+(\S+)",s,re.M)
    if f=="Audit.lean":
        if imports != ["Challenge","Solution"]: sys.exit("unexpected audit imports")
    elif not imports or not all(x.startswith("Mathlib.") for x in imports):
        sys.exit(f+" needs Mathlib-only imports")
    print(f, "source scan OK")
PY
paths=()
while IFS= read -r pkg; do
  d="$packages/$pkg/.lake/build/lib/lean"
  if [[ -d "$d" && -f "$d/Mathlib/Analysis/InnerProductSpace/PiL2.olean" ]]; then found=yes; fi
  [[ -d "$d" ]] && paths+=("$d")
done < <(python3 -c 'import json; print(*(x["name"] for x in json.load(open("lake-manifest.json"))["packages"]),sep="\n")')
[[ "${found:-}" = yes ]] || { echo 'Missing mathlib cache'; exit 1; }
export LEAN_PATH="$(IFS=:; echo "${paths[*]}")"
echo 'Compiling independent Challenge in isolation with -DwarningAsError=true'
(cd "$tmp/challenge" && lean -DwarningAsError=true -o Challenge.olean Challenge.lean)
echo 'Compiling independent Solution in isolation with -DwarningAsError=true'
(cd "$tmp/solution" && lean -DwarningAsError=true -o Solution.olean Solution.lean)
export LEAN_PATH="$tmp/challenge:$tmp/solution:$LEAN_PATH"
echo 'Checking exact theorem types and axioms'
(cd "$tmp/audit" && lean -DwarningAsError=true -o Audit.olean Audit.lean) | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re, pathlib, sys
s = pathlib.Path(sys.argv[1]).read_text()
targets = re.findall(r'^def (\w+) : Prop :=',pathlib.Path("Challenge.lean").read_text(), re.M)
if len(targets)!=6: sys.exit("unexpected number of targets")
for ns in ["DLP","Audit"]:
    for name in targets:
        n=ns+"."+name
        results = re.findall(r"'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",s)
        if len(results)!=1 or set(x.strip() for x in results[0].split(","))!={"propext","Classical.choice","Quot.sound"}:
            sys.exit("unexpected axiom list for "+n)
print("All six theorem pairs passed the exact axiom check.")
PY

echo 'Kernel replay of the project declarations against their imports'
export LEAN_PATH="$tmp/audit:$LEAN_PATH"
for unit in Challenge Solution Audit; do
  echo "leanchecker --verbose $unit"
  leanchecker --verbose "$unit"
done
echo 'Verification completed successfully.'
