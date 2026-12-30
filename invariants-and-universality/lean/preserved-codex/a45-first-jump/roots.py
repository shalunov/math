"""Verify the target and axiom list in the pinned Lean 4.35 export."""
import json
from pathlib import Path
import sys

targets = Path(sys.argv[1]).read_text().splitlines()
assert targets and len(targets) == len(set(targets))
names = {0: ""}
axioms = set()
roots = {}
excluded = {
    "FirstJump.Shifted.degree_selection_ad",
    "FirstJump.Shifted.shifted_ad",
    "FirstJump.Shifted.iv_ad",
}
with Path(sys.argv[2]).open("rb") as stream:
    for line in stream:
        if not line.startswith((b'{"in":', b'{"thm":', b'{"def":', b'{"axiom":')):
            continue
        rec = json.loads(line)
        if "in" in rec:
            fragment = rec.get("str", rec.get("num"))
            prefix = names[fragment["pre"]]
            value = fragment.get("str", fragment.get("i"))
            names[rec["in"]] = (prefix + "." if prefix else "") + str(value)
            continue
        kind, obj = next(iter(rec.items()))
        name = names[obj["name"]]
        assert name not in excluded, name
        if kind == "axiom":
            assert not obj["isUnsafe"]
            axioms.add(name)
        elif name in targets:
            assert name not in roots
            exp = "def" if name == "FirstJump.Recovery.limitsOf" else "thm"
            assert kind == exp and obj.get("safety","safe") == "safe", (name, kind)
            roots[name] = kind, obj["name"], obj["type"], obj["value"]
assert set(roots) == set(targets), set(targets) - set(roots)
assert axioms == {"Quot.sound", "Classical.choice", "propext"}, axioms
print("Axioms", *sorted(axioms), sep="\t")
print("Declaration", "Kind", "Name ID", "Type ID", "Value ID", sep="\t")
for name in targets:
    print(name, *roots[name], sep="\t")
