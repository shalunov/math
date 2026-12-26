"""Restore exactly the pinned public Lean imports into a fresh extraction."""
import csv
import hashlib
import os
import pathlib
import subprocess
import urllib.request
from concurrent.futures import ThreadPoolExecutor

REV = 'c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32'
EXPECTED = '9270c081e2de74ccde3efc75c7830d348cc6d91c'
GIT = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'

def gitblob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def prepare(row):
    m,p,b,h = row
    dst = pathlib.Path('provider')/(m+'.lean')
    if dst.exists():
        data = dst.read_bytes()
    else:
        with urllib.request.urlopen('https://raw.githubusercontent.com/shalunov/math/'+REV+'/'+p) as r:
            data = r.read()
    if hashlib.sha256(data).hexdigest()!=h or gitblob(data)!=b:
        raise ValueError('public source digest mismatch: '+p)
    if not dst.exists():
        dst.write_bytes(data)

if __name__ == '__main__':
    os.chdir(pathlib.Path(__file__).resolve().parent)
    if subprocess.check_output(['lean','--githash'],text=True).strip()!=GIT:
        raise ValueError('wrong Lean toolchain')
    path = pathlib.Path('provider/source-order.tsv')
    if gitblob(path.read_bytes())!=EXPECTED:
        raise ValueError('unexpected provider source order')
    with path.open() as f:
        rows = list(csv.reader(f,delimiter='\t'))[1:]
    with ThreadPoolExecutor(4) as ex:
        list(ex.map(prepare, rows))
    out = pathlib.Path('build')
    out.mkdir(exist_ok=True)
    os.environ['LEAN_PATH'] = str(out.resolve())
    for module,*_ in rows:
        obj = out/(module+'.olean')
        if obj.exists():
            raise ValueError('use a fresh extraction with empty build/')
        subprocess.run(['lean','-j3','-R','provider','-o',str(obj),'provider/'+module+'.lean'],check=True)
