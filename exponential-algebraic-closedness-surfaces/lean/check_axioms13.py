"""Fail closed on missing declarations, unexpected output or additional axioms."""
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent
source = '\n'.join((root / fn).read_text() for fn in ['Scalar13.lean', 'Terms13.lean', 'Cuts13.lean', 'Regular13.lean', 'Partition13.lean', 'Packets13.lean', 'Affine13.lean', 'Lipschitz13.lean', 'Selector13.lean', 'Speed13.lean', 'Inverse13.lean', 'Curves13.lean', 'Fibres13.lean', 'Enumeration13.lean', 'Atlas13.lean', 'Slabs13.lean', 'Dilations13.lean', 'Carrier13.lean', 'Frontier13.lean'])
if re.search(r'\b(axiom|sorry|admit|native_decide|unsafe|implemented_by|extern|run_tac|run_cmd)\b', source):
    raise SystemExit("unexpected proof escape or trust declaration")
names = []
namespace = []
for line in source.splitlines():
    if line.startswith("namespace "):
        namespace.append(line.split()[1])
    if line.startswith("end "):
        if namespace.pop() != line.split()[1]:
            raise SystemExit("unexpected namespace")
    match = re.match(r'^(?:@\[simp\] )?theorem ([^ ]+)', line)
    if match:
        names.append(".".join(namespace + [match.group(1)]))

audit = (root / "Audit13.lean").read_text()
if names != re.findall(r'^#print axioms (.+)$', audit, re.M):
    raise SystemExit("audit is missing a public theorem")
allowed = {"propext", "Quot.sound", "Classical.choice"}
seen = {}
log = pathlib.Path(sys.argv[1]).read_text()
for name, values in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
    axioms = {x.strip() for x in values.split(",") if x.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"unexpected axioms for {name} {axioms - allowed}")
    seen[name] = axioms
if set(names) != set(seen) or not names:
    raise SystemExit(f"declaration mismatch {set(names) ^ set(seen)}")
print("Audited", len(names), "public theorem declarations")
print("Axioms in union", sorted(set().union(*seen.values())))

