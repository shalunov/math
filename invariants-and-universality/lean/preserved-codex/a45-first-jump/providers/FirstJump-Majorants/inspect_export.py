"""Check the named theorem roots and the exact axiom set in a Lean 4.35 export."""
import json, sys
from pathlib import Path

targets = Path(sys.argv[1] if len(sys.argv) > 1 else "targets").read_text().splitlines()
wanted = set(targets)
assert len(targets) == len(wanted) == (4 if len(sys.argv) > 1 else 25)
names = {0: ""}
records = {}
axioms = set()
with Path(sys.argv[2] if len(sys.argv) > 2 else "build/terms.ndjson").open("rb") as f:
    for line in f:
        if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
            continue
        obj = json.loads(line)
        if "in" in obj:
            n = obj.get("str", obj.get("num"))
            pre = names[n["pre"]]
            suffix = str(n.get("str", n.get("i")))
            names[obj["in"]] = pre + "." + suffix if pre else suffix
        elif "axiom" in obj:
            a = obj["axiom"]
            assert not a["isUnsafe"]
            axioms.add(names[a["name"]])
        else:
            t = obj["thm"]
            name = names[t["name"]]
            if name in wanted:
                assert name not in records
                records[name] = (t["name"], t["type"], t["value"])
assert axioms == {"propext", "Quot.sound", "Classical.choice"}, axioms
assert records.keys() == wanted, wanted - records.keys()
print("Axioms", *sorted(axioms), sep="\t")
print("Theorem", "Name ID", "Type expression ID", "Proof expression ID", sep="\t")
for t in targets:
    print(t, *records[t], sep="\t")
