"""Read the named theorem records in a Lean 4.35 text export.
Uses the same name and expression fields as Majorants' inspect_export.py.
"""
from pathlib import Path
import json
import sys


def check_export(path, targets):
    names = {0: ""}
    results = {}
    axioms = set()
    with path.open("rb") as handle:
        for line in handle:
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                pair = obj.get("str") or obj["num"]
                prefix = names[pair["pre"]]
                word = str(pair["str"] if "str" in pair else pair["i"])
                names[obj["in"]] = f"{prefix}.{word}" if prefix else word
                continue
            if "axiom" in obj:
                info = obj["axiom"]
                if info["isUnsafe"]:
                    raise ValueError("unsafe axiom in proof closure")
                axioms.add(names[info["name"]])
                continue
            thm = obj["thm"]
            label = names[thm["name"]]
            if label in targets:
                if label in results:
                    raise ValueError(f"duplicate theorem {label}")
                results[label] = [thm[key] for key in ["name", "type", "value"]]
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(axioms)
    if results.keys() != set(targets) or len(results) != len(targets):
        raise ValueError(f"unexpected roots or duplicates {set(targets) - results.keys()}")
    print("Axioms", *sorted(axioms), sep="\t")
    print("Theorem", "Name ID", "Type ID", "Proof ID", sep="\t")
    for name in targets:
        print(name, *results[name], sep="\t")


check_export(Path(sys.argv[1]), Path("targets").read_text().splitlines())
