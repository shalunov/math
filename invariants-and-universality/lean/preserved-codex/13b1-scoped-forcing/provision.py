"""Materialize only the pinned public provider files, refusing to replace local edits."""
from pathlib import Path
import hashlib, urllib.request
from concurrent.futures import ThreadPoolExecutor
def get(line):
    rev,blob,size,path=line.split()
    p=Path('deps')/Path(path).name
    def check(data):
        assert len(data)==int(size),path
        assert hashlib.sha1(b'blob '+size.encode()+b'\0'+data).hexdigest()==blob,path
    if p.exists():
        check(p.read_bytes())
    else:
        url='https://raw.githubusercontent.com/shalunov/math/'+rev+'/'+path
        with urllib.request.urlopen(url,timeout=60) as response:
            src=response.read()
        check(src)
        with p.open('xb') as f:
            f.write(src)
    print('verified',p.name,blob)
Path('deps').mkdir(exist_ok=True)
with ThreadPoolExecutor(max_workers=4) as ex:
    list(ex.map(get,Path('public-pins.txt').read_text().splitlines()))
