"""Record the unique object backing every module Lean actually imported.

Run in the bundle root with audit/env.sh sourced after the strict build.
The input log comes from Imports.lean against that same build.
"""
import csv
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from inventory import read_tsv, require, write_tsv

imports, output = map(Path, sys.argv[1:])
rows = read_tsv(Path("receipts/modules.tsv"))
project = {r["module"]: r for r in rows}
raw = imports.read_text().splitlines()
mods = [s for s in raw if "\t" not in s]
owners = dict(s.split("\t") for s in raw if "\t" in s)
require(len(set(mods)) == len(mods), "repeated imports")
require(set(project) <= set(mods), "missing provider")
require(set(owners.values()) <= set(project), "owner outside project")
require(set(Path("audit/roots.txt").read_text().split()) <= owners.keys(), "roots")
require(owners["IUActualGroundForcing.same_extension_reader"] == "IUActualGround", "reader")
require(owners["IU1071Corrected.printed_finite_readout_10_7_1"] == "IU1071Corrected", "decoder")
require(owners["IU1081.section_10_8_1"] == "IUAll1081", "endpoint")
roots = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)]
base = Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())
roots.append(base / "lib/lean")
audit = []
for m in mods:
    rel = Path(*m.split(".")).with_suffix(".olean")
    paths = [(i,p / rel) for i,p in enumerate(roots) if (p / rel).is_file()]
    require(len(paths) == 1, f"unique object for {m}: {paths}")
    i,p = paths[0]
    if i in (0,1):
        comp = ("new","public")[i]
        require(project[m]["kind"] == comp, m)
    else:
        comp = "Lean" if i == len(roots)-1 else roots[i].parents[3].name
        require(m not in project, m)
    audit.append(dict(module=m,component=comp,olean_sha256=sha256(p.read_bytes()).hexdigest()))
write_tsv(output,["module","component","olean_sha256"],audit)
print(len(mods), "uniquely resolved modules,", len(project), "project providers,", len(owners),
      "named declaration owners.")
