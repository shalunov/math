"""Prepare ordinary --setup input for public module imports using the installed toolchain."""
import json, os, subprocess, sys
from pathlib import Path

prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
roots = [Path(s).resolve() for s in os.environ["LEAN_PATH"].split(os.pathsep) if s]
roots.append(prefix / "lib" / "lean")
arts = {}
for base in roots:
    if not base.is_dir():
        continue
    for path in base.rglob("*.olean"):
        name = ".".join(path.relative_to(base).with_suffix("").parts)
        if name in ('Scalar13', 'Terms13', 'Cuts13', 'Regular13', 'Partition13', 'Packets13', 'Affine13', 'Lipschitz13', 'Selector13', 'Speed13', 'Inverse13', 'Curves13', 'Fibres13', 'Enumeration13', 'Atlas13', 'Slabs13', 'Dilations13', 'Carrier13', 'Frontier13') or name in arts:
            continue
        sig, ir = path.with_suffix(".ir.sig"), path.with_suffix(".ir")
        if sig.is_file() and ir.is_file():
            arts[name] = [[str(path)], [str(sig), str(ir)]]
setup = dict(isModule=True, dynlibs=[], plugins=[], options={}, importArts=arts)
dest = Path(sys.argv[1])
for name in ['Scalar13', 'Terms13', 'Cuts13', 'Regular13', 'Partition13', 'Packets13', 'Affine13', 'Lipschitz13', 'Selector13', 'Speed13', 'Inverse13', 'Curves13', 'Fibres13', 'Enumeration13', 'Atlas13', 'Slabs13', 'Dilations13', 'Carrier13', 'Frontier13', 'JointReplay13', 'Audit13', 'Review13', 'HigherGap13', 'SurfaceGap13']:
    (dest / (name+".json")).write_text(json.dumps(dict(name=name, **setup)))
