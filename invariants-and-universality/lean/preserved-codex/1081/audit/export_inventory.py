"""Inspect the named proof roots and all axiom declarations in leanexport NDJSON."""
import json
import sys

names = {0: ""}
roots = set(open("audit/roots.txt").read().splitlines())
found = set()
axioms = set()
with open(sys.argv[1], "rb") as f:
    for line in f:
        if line.startswith(b'{"in":'):
            rec = json.loads(line)
            path = rec.get("str", rec.get("num"))
            parent = names[path["pre"]]
            component = str(path.get("str", path.get("num")))
            names[rec["in"]] = (parent + "." if parent else "") + component
        elif line.startswith(b'{"axiom":'):
            obj = json.loads(line)["axiom"]
            name = names[obj["name"]]
            assert not obj["isUnsafe"]
            print("axiom", name, "type", obj["type"])
            axioms.add(name)
        elif line.startswith(b'{"thm":'):
            obj = json.loads(line)["thm"]
            name = names[obj["name"]]
            if name in roots:
                found.add(name)
                print("theorem", name, "type", obj["type"], "proof", obj["value"])
assert roots == found, roots - found
assert axioms == {"propext", "Quot.sound", "Classical.choice"}, axioms
print("Confirmed", len(roots), "named roots and exactly the three standard axioms.")
