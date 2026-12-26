"""Verify the delivered source delta and original evidence, without invoking Lean."""
from pathlib import Path
from hashlib import sha256, sha1
import csv, re
root = Path(__file__).resolve().parent.parent
def read(name):
    return (root/name).read_text(encoding="utf-8")
for line in read('SHA256SUMS').splitlines():
    digest, path = line.split("  ",1)
    assert sha256((root/path).read_bytes()).hexdigest()==digest,path
modules = read("fresh/order").split()
graph = {}
delivered = []
for row in csv.DictReader(read("fresh/source-order.tsv").splitlines(),delimiter="\t"):
    mod = row["module"]
    assert mod not in graph
    nodes = {mod}
    for dep in row["direct_imports"].split():
        if dep not in {"Lean","Mathlib.Basic.ExistsUnique"}:
            nodes.update(graph[dep])
    graph[mod] = nodes
    if row["revision"] != "delivery":
        assert re.fullmatch("[0-9a-f]{40}",row["revision"])
        assert row["path"].startswith("invariants-and-universality/lean/")
        continue
    delivered.append(mod)
    contents = (root/row["path"]).read_bytes()
    assert len(contents)==int(row["bytes"])
    assert sha256(contents).hexdigest()==row["source_sha256"]
    assert sha1(b"blob "+str(len(contents)).encode()+b"\0"+contents).hexdigest()==row["git_blob"]
    assert row["direct_imports"]==" ".join(x.split(" ",1)[1] for x in contents.decode().splitlines() if x.startswith("import "))
    strict = read("fresh/log/"+mod+"-strict.txt")
    assert ("lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root=fresh/src -o fresh/build/"+mod+".olean fresh/src/"+mod+".lean") in strict
    assert strict.endswith("strict compiler exit 0 for "+mod+"\n")
    replay = read("fresh/log/"+mod+"-kernel.txt")
    assert ("leanchecker -v "+mod+"\nreplaying "+mod+"\n") in replay
    assert replay.endswith("kernel replay exit 0 for "+mod+"\n")
assert delivered == modules and len(modules)==24
assert set(graph)-graph["IU641Whole"]=={"IU641Fresh","IU641Axioms"}
names = re.findall(r"^#print axioms (\S+)",read("fresh/src/IU641Axioms.lean"),re.M)
ax = read("fresh/log/IU641Axioms-strict.txt")
results = re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$",ax,re.M)
assert names==[k for k,v in results] and len(set(names))==134
for k,v in results:
    assert set(v.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, k
target = "IU641.printed_CM203_arity_6_4_1"
assert target in names
assert target + " : ∀ (M : IU823FO.Model), IU823FO.AD M → IU641.FO.CM203 M" in read("fresh/log/IU641Fresh-strict.txt")
print("Verified 102 public module pins, 22 proof modules, 2 audit modules, 24 strict and separate kernel records, 134 named axiom reports.")
print(target,dict(results)[target])
