"""Match the actual transitive imports with A.4.3, Minima, Majorants, Coding and Transfer receipts."""
from pathlib import Path
import hashlib, os, re
a43 = Path(os.environ["RROOT"])
approved = {}
for pin in ["pins/StockObjects.sha256","evidence/LocalObjects.sha256","pins/WalkObjects.sha256","pins/ExtractionObjects.sha256"]:
    for row in (a43/pin).read_text().splitlines():
        h, f = row.split()
        approved[f]=h
done, public = set(), {}
vendor = {name:{} for name in ["Minima","Majorants","Coding","Transfer"]}
def visit(mod):
    if mod in done or mod in {"Init","Lean","Std"}: return
    done.add(mod)
    src = Path(mod.replace(".","/")+".lean")
    obj = "build/"+mod.replace(".","/")+".olean"
    if mod.startswith("FirstJump.") and mod.split(".")[1] in vendor:
        name=mod.split(".")[1]
        src = Path("build",name.lower())/src
        vendor[name][obj] = hashlib.sha256(Path(obj).read_bytes()).hexdigest()
    elif not mod.startswith("FirstJump.Internal.Shifted"):
        src = a43/src if (a43/src).exists() else a43/"stock"/src
        public[obj] = hashlib.sha256((a43/obj).read_bytes()).hexdigest()
        assert public[obj]==approved[obj], obj
    for n in re.findall(r'^import ([\w.]+)',src.read_text(),re.M):
        visit(n)
visit("FirstJump.Internal.Shifted")
for obj in public:
    assert not Path(obj).exists(), "local shadow "+obj
for name, files in vendor.items():
    origin=Path("build",name.lower())
    if name=="Coding": origin /= "internal"
    other = {} if name=="Transfer" else {row.split()[1]:row.split()[0] for row in (origin/"evidence/Objects.sha256").read_text().splitlines() if "build/FirstJump/" in row}
    if name=="Transfer": other={"build/"+row.split()[1]:row.split()[0] for row in (origin/"receipts/Objects.sha256").read_text().splitlines() if "FirstJump/Transfer/" in row}
    assert files==other, (name, list(set(other)-set(files))[:5], list(set(files)-set(other))[:5])
for pin in ["build/minima/ProviderObjects.sha256","build/majorants/evidence/ProviderObjects.sha256","build/transfer/receipts/Providers.sha256"]:
    expected = {row.split()[1]:row.split()[0] for row in Path(pin).read_text().splitlines()}
    assert expected.items() <= public.items(), list(set(expected)-set(public))[:5]
Path("build/replay").mkdir(exist_ok=True)
for group, files in [("Providers",public),*vendor.items()]:
    txt = "".join(f"{h}  {obj}\n" for obj,h in sorted(files.items()))
    path = group+".sha256"
    Path("build/replay", path).write_text(txt)
    pin = Path("receipts",path)
    if pin.exists(): assert pin.read_text()==txt, path
    print(group,len(files))
print("Total including Shifted",len(done))
