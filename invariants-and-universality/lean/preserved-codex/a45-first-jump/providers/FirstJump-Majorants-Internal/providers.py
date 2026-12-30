"""Materialize exactly the pinned public proof closure in a fresh build tree."""
import hashlib, os, re, shutil, subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
book=Path(os.environ['FIRSTJUMP_BOOK']).resolve()
rr=Path(os.environ['RR']).resolve()
subprocess.run(["sha256sum","--quiet","-c",str(root/"evidence/PublicRules.sha256")],cwd=rr,check=True)
dest=root/'build/cold'
dest.mkdir(exist_ok=True, parents=True)
stock = {path.removeprefix('../deps/book/'): name for name,path,_ in
         (line.split('\t') for line in (rr/'stock.tsv').read_text().splitlines())}
rules=['.PHONY: all', 'all: build/RR/ModelCubePayoff.olean']
for line in (root/'evidence/Providers.sha256').read_text().splitlines():
    sha, path = line.split()
    src = book/path
    assert hashlib.sha256(src.read_bytes()).hexdigest() == sha
    if path in stock:
        out=Path('stock')/(stock[path].replace('.','/')+'.lean')
    else:
        out=src.relative_to(rr)
        assert str(out).startswith('RR/Model')
        imports=re.findall(r'^import ([\w.]+)',src.read_text(),re.M)
        target='build/'+str(out.with_suffix('.olean'))
        deps=' '.join('build/'+name.replace('.','/')+'.olean' for name in imports)
        rules += [f'{target}: {out} {deps}',
                  '\tlean -j2 -DwarningAsError=true -o $@ $<']
    (dest/out).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src,dest/out)
for d in ['logs','build/RR']:
    (dest/d).mkdir(parents=True,exist_ok=True)
(dest/'Model.mk').write_text('\n'.join(rules)+'\n')
env=dict(os.environ,LEAN_PATH=str(dest/'build'),RROOT=str(dest))
subprocess.run(['make', '-j'+os.environ.get('JOBS','3'), '-f', str(rr/'StrictStock.mk'),
                '-f', 'Model.mk', 'all'],cwd=dest,env=env,check=True)
