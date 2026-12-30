"""Materialize, hash and optionally build the public providers used here."""
import argparse
import hashlib
import re
from pathlib import Path
import subprocess
import os

parser = argparse.ArgumentParser()
parser.add_argument('book', type=Path)
parser.add_argument('--output', type=Path, help='Build dependencies from raw pinned sources')
parser.add_argument('--write-manifest', action='store_true')
args = parser.parse_args()
book = args.book.resolve()
project = Path(__file__).resolve().parent.parent
stock = book / 'invariants-and-universality/lean/preserved-codex/a43-relative-randomness'
paths = {}
for line in (stock/'stock.tsv').read_text().splitlines():
    module, src, digest = line.split('\t')
    assert src.startswith('../deps/book/')
    paths[module] = (book/src.removeprefix('../deps/book/'),digest)
files = {}
def visit(module):
    if module in files or module in ('Init','Lean','Std') or module.startswith(('Init.', 'Lean.', 'Std.', 'Mathlib.', 'Batteries.', 'Aesop.', 'Qq.', 'Plausible.', 'ProofWidgets.')):
        return
    name = Path(module.replace('.', '/') + '.lean')
    if module.startswith('FirstJump.'):
        path = project/name
    elif module in paths:
        path, expected = paths[module]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, path
    else:
        path = stock/name
    for dep in re.findall(r'^(?:public )?import +(?:all +)?([a-zA-Z0-9_.]+)',path.read_text(),re.M):
        visit(dep)
    files[module] = path
visit('FirstJump.Prescribed')
files = {m:f for m,f in files.items() if not m.startswith('FirstJump.')}
manifest = ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(book)}\n'
                   for m,f in sorted(files.items()))
receipt = project/'seven/evidence/Providers.sha256'
if args.write_manifest:
    receipt.write_text(manifest)
elif receipt.read_text() != manifest:
    raise SystemExit('Source pins differ')
print(f'Checked {len(files)} public Lean sources')
if args.output:
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    for m,path in files.items():
        mod = Path(m.replace('.', '/'))
        src = out/mod.with_suffix('.lean')
        src.parent.mkdir(parents=True,exist_ok=True)
        data = path.read_bytes()
        obj = src.with_suffix('.olean')
        if src.exists() and src.read_bytes()==data and obj.exists():
            continue
        if obj.exists():
            raise SystemExit(f'Stale source for {m}. Use a fresh directory')
        src.write_bytes(data)
        print(m,flush=True)
        subprocess.run(['lean','-j2','-DwarningAsError=true','-o',str(obj),str(src.relative_to(out))],
                       cwd=out,env=dict(os.environ,LEAN_PATH=str(out)+":"+os.getenv("LEAN_PATH","")),check=True)
