"""Bind the ordinary Lean files to their strict and kernel transcripts."""
import collections
import csv
import hashlib
from pathlib import Path
import re

out = Path("receipts")
order = Path("order").read_text().split()
assert len(order) == len(set(order)) and order[-1] == "Audit1077Seed"
audit = (out / (order[-1] + ".compile")).read_text()
rows = [line.split(" ",3) for line in audit.splitlines() if line.startswith("AXIOMS ")]
counts = collections.Counter(r[1] for r in rows)
assert set(counts) == set(order[:-1])
assert len({r[2] for r in rows}) == len(rows)
assert f"Standard axiom audit passed on {len(rows)} declarations across {len(counts)} modules." in audit
allowed = {"propext","Classical.choice","Quot.sound"}
for _,mod,decl,ax in rows:
    assert set(re.findall(r"[a-zA-Z_.]+",ax)) <= allowed, (mod,decl,ax)
reports = re.findall(r"^'.*?' (?:depends on axioms|does not depend on any axioms)",audit,re.M)
assert len(reports) == Path("src/Audit1077Seed.lean").read_text().count("#print axioms ")
assert not re.search(r"\b(sorryAx|native_decide|admit)\b",audit)
inputs = list(csv.DictReader((out/"inputs.tsv").open(),delimiter="\t"))
donors = set(d["module"] for d in inputs)
checked = ["module\tgit_blob\tsource_sha256\tolean_sha256\tstrict_t0_exit\tnamed_kernel_exit\taudited_declarations"]
for m in order:
    source = Path("src")/(m+".lean")
    b = source.read_bytes()
    for dep in re.findall(r"^import (\S+)",b.decode(),re.M):
        assert dep.startswith(("Lean.","Mathlib.")) or dep in donors, (m,dep)
    donors.add(m)
    sha = hashlib.sha256(b).hexdigest()
    blob = hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
    c = (out/(m+".compile")).read_text()
    k = (out/(m+".kernel")).read_text()
    assert c.startswith("+ lean -s131072 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ")
    assert c.endswith("lean exit=0\n") and "\n"+sha+"  "+m+".lean\n" in c
    assert "error:" not in c and "warning:" not in c
    obj = re.findall(r"^([0-9a-f]{64})  (\S+/"+m+r"\.olean)$",c,re.M)
    assert len(obj) == 1
    digest,fn = obj[0]
    if Path(fn).is_file():
        assert digest == hashlib.sha256(Path(fn).read_bytes()).hexdigest()
    assert k.splitlines() == ["+ leanchecker --verbose "+m,"replaying "+m,
                             "+ echo 'leanchecker exit=0'","leanchecker exit=0"]
    checked.append("\t".join([m,blob,sha,digest,"0","0",str(counts[m])]))
receipt = out/"checked.tsv"
content = "\n".join(checked)+"\n"
if receipt.exists():
    assert receipt.read_text() == content
else:
    receipt.write_text(content)
print("Strict compilations and named kernel checks",len(order))
print("Named axiom reports",len(reports))
print("Expanded axiom reports",len(rows))
