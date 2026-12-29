import json, hashlib
from pathlib import Path
wanted = set(Path("named.txt").read_text().split())
found, axioms = set(), set()
names = {0:''}
h = hashlib.sha256()
with Path("../scratch/proof.ndjson").open("rb") as f:
    for raw in f:
        h.update(raw)
        if raw.startswith(b'{"in":'):
            row = json.loads(raw)
            field = row.get("str", row.get("num"))
            names[row["in"]] = (names[field["pre"]] + "." + str(field.get("str", field.get("i")))).lstrip(".")
        elif raw.startswith(b'{"axiom":'):
            dec = json.loads(raw)["axiom"]
            axioms.add(names[dec["name"]])
            assert not dec["isUnsafe"]
        elif raw.startswith(b'{"thm":'):
            dec = json.loads(raw)["thm"]
            name = names[dec["name"]]
            if name in wanted:
                print(name, dec["name"], dec["type"], dec["value"])
                found.add(name)
assert wanted == found
assert axioms == {"propext","Classical.choice","Quot.sound"}
print(sorted(axioms))
print(h.hexdigest())
