"""Validate the per-module and axiom receipts against the proof source files."""
from pathlib import Path
from hashlib import sha256
import re, sys
folder = Path(sys.argv[1])
modules = sorted(Path("src").glob("IU233*.lean"))
assert len(modules)==7
for f in modules:
 for kind in ["compile","kernel"]:
  log = (folder / (f.stem+"."+kind+".log")).read_text()
  assert "exit=0\n" in log and "error:" not in log and "warning:" not in log
  assert sha256(f.read_bytes()).hexdigest()+"  "+str(f) in log
  if kind=="kernel": assert "replaying "+f.stem+"\n" in log
  else: assert "--trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true" in log
  obj = Path("build") / (f.stem+".olean")
  if obj.exists(): assert sha256(obj.read_bytes()).hexdigest()+"  "+str(obj) in log
a=(folder/"Audit233.axioms.log").read_text()
assert "exit=0\n" in a and "error:" not in a and "warning:" not in a
assert sha256(Path("src/Audit233.lean").read_bytes()).hexdigest() in a
results=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",a)
assert len(results)==25
assert results[-1][0]=="InvariantsUniversality.Resampling.Collision.printed_collapse_or_avoidance_2_3_3"
for n,r in results:
 assert {x.strip() for x in r.split(",")} <= {"propext","Classical.choice","Quot.sound"}, (n,r)
print("Seven compile receipts, seven named replays and 25 axiom reports verified.")
