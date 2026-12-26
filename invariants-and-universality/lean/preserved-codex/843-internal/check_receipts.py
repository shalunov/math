"""Bind the retained compiler, axiom and named kernel transcripts to this delta."""
import csv
import hashlib
from pathlib import Path
import re
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def read(name):
    return Path(name).read_text()
def imports(name):
    return re.findall(r"^(?:public )?import (\S+)", read(name), re.M)
def log(name):
    return read("receipts/"+name+".log")
def validate():
    modules = read("modules.txt").split()
    delta = [s.split("\t") for s in read("delta.tsv").splitlines()]
    assert [r[0] for r in delta] == modules
    decl = []
    with open("providers.tsv") as file:
        providers = list(csv.DictReader(file, delimiter="\t"))
    graph = {p["module"]:p["imports"].split() for p in providers}
    assert len(graph)==272
    strict = log("strict")
    assert re.findall(r"^exit=0 (\S+)$",strict,re.M)==modules
    for mod, digest, deps in delta:
        path = mod+".lean"
        assert digest == sha(path) and (digest+"  "+path) in strict
        assert ("-DrelaxedAutoImplicit=false -o $BUILD/out/"+mod+".olean "+path) in strict
        assert re.search(r"^[a-f0-9]{64}  "+mod+r"\.olean$",strict,re.M)
        assert deps.split() == imports(path)
        assert set(deps.split()) <= set(graph)
        graph[mod]=deps.split()
        for i,line in enumerate(read(path).splitlines(),1):
            m = re.match(r"^(theorem|def|scoped instance) (\S+)",line)
            if m:
                decl.append((mod,m[1].split()[-1],"IU843FO."+m[2],str(i)))
    pending = ["Endpoint843"]
    used = set()
    while pending:
        n = pending.pop()
        if n in used:
            continue
        used.add(n)
        pending.extend(graph.get(n,[]))
    assert used == set(graph) | {"Lean","Mathlib.ModelTheory.Definability","Mathlib.ModelTheory.Semantics"}
    assert read("declarations.tsv").splitlines()==["\t".join(d) for d in decl]
    names = [d[2] for d in decl]
    proofs = [d[2] for d in decl if d[1]=="theorem"]
    for mod in ("Audit843","Axioms843"):
        assert sha(mod+".lean")+"  "+mod+".lean" in log(mod)
        assert log(mod).endswith("exit=0 "+mod+"\n")
    assert "IU843FO.printed_bounding_8_4_3.{u}" in log("Audit843")
    lines = log("Axioms843").splitlines()[2:-1]
    assert len(lines)==len(names)==len(set(names))
    allowed={"propext","Classical.choice","Quot.sound"}
    for name,row in zip(names,lines):
        assert row.startswith("'"+name+"' ")
        rest=row[len(name)+3:]
        if rest == "does not depend on any axioms":
            continue
        m=re.fullmatch(r"depends on axioms: \[(.+)\]",rest)
        assert m and set(m[1].split(", ")) <= allowed, row
    kernel=log("kernel")
    assert kernel.endswith("exit=0 named kernel\n")
    assert set(re.findall(r"^AXIOM (\S+)$",kernel,re.M)) == allowed
    assert re.findall(r"^PASS (\S+) equal statement, proof and universe parameters$",kernel,re.M)==proofs
    print("Verified",len(modules),"new modules,",len(providers),"public modules,",
          len(decl),"axiom checks and",len(proofs),"named kernel checks.")
    print(re.search(r"Fresh kernel replay of \d+ declarations",kernel)[0])
    print(lines[-1])
if __name__=="__main__":
    validate()
