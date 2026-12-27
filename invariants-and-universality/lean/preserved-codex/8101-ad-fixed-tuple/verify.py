"""Offline receipt and dependency verification, without running Lean."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess

if not __debug__:
    raise SystemExit("Run without -O")
parser = argparse.ArgumentParser()
parser.add_argument("--git-dir")
parser.add_argument("--lean-src", type=Path)
opt = parser.parse_args()
root = Path(__file__).resolve().parent
def sha(b):
    return hashlib.sha256(b).hexdigest()
def blob(b):
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()
def raw(name):
    return (root / name).read_bytes()
def tab(name):
    with (root / "final" / (name + ".tsv")).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))

items = {}
for line in raw("SHA256SUMS").decode().splitlines():
    digest, path = line.split("  ", 1)
    assert path not in items and sha(raw(path)) == digest, path
    items[path] = digest
for a in tab("public"):
    if a["archive_path"]:
        data = raw(a["archive_path"])
        assert sha(data) == a["sha256"] and blob(data) == a["git_blob"]
    if opt.git_dir:
        data = subprocess.check_output(["git", "--git-dir=" + opt.git_dir, "show",
                                         a["revision"] + ":" + a["public_path"]])
        assert sha(data) == a["sha256"] and blob(data) == a["git_blob"]
assert raw("printed/8.10.1.tex") == b"".join(raw("printed/InvariantChoice.tex").splitlines(True)[1513:1633])
lookup = {}
graph = tab("dependencies")
headers = raw("final/headers.tsv").decode().splitlines()
assert len(graph) == len(headers) == 2398
for j,(a,line) in enumerate(zip(graph,headers),1):
    m,ds = line.split("\t")
    assert a["order"] == str(j) and m == a["module"] and m not in lookup
    deps = dict.fromkeys(k for k in ds.split(",") if k)
    assert a["direct_import_rows"] == ",".join(lookup[k]["order"] for k in deps)
    lookup[m] = a
    if a["package"] != "lean4":
        assert items[a["path"]] == a["sha256"]
    elif opt.lean_src:
        assert sha((opt.lean_src / a["path"].removeprefix("src/")).read_bytes()) == a["sha256"]
checked = {}
for a in tab("checks"):
    m = a["module"]
    assert a["source"] == lookup[m]["path"]
    assert items[a["source"]] == lookup[m]["sha256"] == a["source_sha256"]
    assert items[a["receipt"]] == a["receipt_sha256"]
    log = raw(a["receipt"]).decode()
    assert "--trust=0" in log and "-DwarningAsError=true" in log
    assert a["source_sha256"] in log and log.endswith("exit 0\n")
    if a["role"] == "new":
        assert "-DautoImplicit=false" in log and items[a["kernel"]] == a["kernel_sha256"]
        replay = raw(a["kernel"]).decode()
        assert a["object_sha256"] in replay and a["source_sha256"] in replay
        assert replay.endswith("replaying " + m + "\nexit 0\n")
        checked[m] = a["object_sha256"]
assert len(checked) == 4 and len(tab("checks")) == 24
for script in ["Kernel","Axioms","Imports"]:
    log = raw("final/" + script + ".log").decode()
    output = "final/headers.tsv" if script == "Imports" else "final/" + script + ".raw"
    assert log.endswith("exit 0\n") and items["audit/" + script + ".lean"] in log
    assert items[output] in log and all(h in log for h in checked.values())
proofs = {line.split("\t")[2] for line in raw("final/Kernel.raw").decode().splitlines()
          if line.startswith("PASS\t")}
axioms = {p[2]:p[3] for p in (line.split("\t") for line in raw("final/Axioms.raw").decode().splitlines())
          if p[0] == "checked"}
assert len(proofs) == 42 and len(axioms) == 64 and proofs <= axioms.keys()
assert "IU8101.FO.fixed_tuple_array" in proofs and "IU8101.FO.q_onto" in proofs
assert all(set(v.split(",")) <= {"","propext","Classical.choice","Quot.sound"} for v in axioms.values())
assert sum(v == "" for v in axioms.values()) == 3
print(f"PASS {len(items)} digests, {len(graph)} modules, 24 compiler receipts, 4 module replays, "
      f"{len(proofs)} kernel terms, {len(axioms)} axiom checks")
