"""Rejoin evidence; optionally materialize exact, already-public provider sources."""
import hashlib, subprocess, sys
from pathlib import Path
root=Path(__file__).resolve().parent
def digest(b): return hashlib.sha256(b).hexdigest()
def write_checked(dest, data, expected):
    if digest(data)!=expected: raise ValueError(str(dest))
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(data)
for name in ('terms.tsv','Axioms.txt'):
    dest=root/'evidence'/name
    expected=(dest.parent/(name+'.sha256')).read_text().split()[0]
    write_checked(dest, b''.join(p.read_bytes() for p in sorted(dest.parent.glob(name+'.part-*'))), expected)
if '--stock' in sys.argv:
    pin='8460a860bba650934c176d30c69b5152e1217967'
    args=sys.argv
    if '--book' in args:
        repo=Path(args[args.index('--book')+1]).resolve()
    else:
        repo=root
    def git(*args):
        return subprocess.check_output(['git','-C',str(repo),*args],stderr=subprocess.DEVNULL)
    try:
        git('cat-file','-e',pin+'^{commit}')
    except subprocess.CalledProcessError:
        if '--book' in args:
            raise SystemExit('The selected checkout does not contain the pinned commit.')
        repo=root.parent/'deps'/'book'
        repo.mkdir(parents=True,exist_ok=True)
        git('init','-q')
        git('fetch','-q','--depth','1','https://github.com/shalunov/math.git',pin)
    for row in (root/'stock.tsv').read_text().splitlines():
        module,path,h=row.split('\t')
        dest=root/'stock'/('/'.join(module.split('.'))+'.lean')
        if dest.exists() and digest(dest.read_bytes())==h: continue
        prefix='../deps/book/'
        if not path.startswith(prefix): raise ValueError(path)
        write_checked(dest,git('show',pin+':'+path[len(prefix):]),h)
