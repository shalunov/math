"""Check all public proof inputs and optionally compile them, in dependency order."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess

def hashes(data):
    return (hashlib.sha1(b"blob %i\0" % len(data) + data).hexdigest(),
            hashlib.sha256(data).hexdigest())

def imports(data):
    return re.findall(r"^(?:public )?import (\S+)", data.decode(), re.M)

def check():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path, help="public shalunov/math checkout")
    ap.add_argument("--compile", action="store_true", help="compile public imports into BUILD/dep")
    ap.add_argument("--source844", type=Path, help="optional parent of separate 844-internal")
    args = ap.parse_args()
    root = Path(__file__).resolve().parent
    with (root/"providers.tsv").open() as src:
        rows = list(csv.DictReader(src, delimiter="\t"))
    found = {"Lean", "Mathlib.ModelTheory.Definability", "Mathlib.ModelTheory.Semantics"}
    files = []
    for r in rows:
        path = args.source / r["path"]
        name = r["module"]
        if args.source844 and name.startswith("IU844"):
            path = args.source844 / "844-internal" / "src" / (name+".lean")
        data = path.read_bytes()
        assert hashes(data) == (r["git_blob"], r["source_sha256"]), path
        assert imports(data) == r["imports"].split(), path
        assert set(imports(data)) <= found and name not in found, name
        found.add(name)
        files.append((name,path.resolve()))
    assert len(files) == 272
    print("Matched every public source and direct import.", flush=True)
    if args.compile:
        out = Path(os.environ["BUILD"]).resolve() / "dep"
        out.mkdir(parents=True,exist_ok=True)
        env = dict(os.environ, LEAN_PATH=str(out)+":"+os.environ["EXTRA"])
        opts = ["lean","--trust=0","-j2","-DautoImplicit=false","-DrelaxedAutoImplicit=false",
                "-DwarningAsError=true"]
        for name,path in files:
            print(name,flush=True)
            subprocess.run(opts+["-o",str(out/(name+".olean")),path.name],
                           env=env,cwd=path.parent,check=True)
if __name__ == "__main__":
    check()
