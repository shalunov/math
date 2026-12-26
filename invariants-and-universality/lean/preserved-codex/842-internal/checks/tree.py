"""Verify the Git tree hash of the pinned Mathlib source checkout."""
from hashlib import sha1
from pathlib import Path
import os,sys,json
def obj(kind,data):
    return sha1(('%s %d\0'%(kind,len(data))).encode()+data).digest()
def git_tree(path):
    entries=[]
    for p in path.iterdir():
        if p.name in ('.git','.lake'): continue
        if p.is_symlink():
            mode,digest='120000',obj('blob',os.readlink(p).encode())
        elif p.is_dir():
            mode,digest='40000',git_tree(p)
            if digest==obj('tree',b''):continue
        elif p.is_file():
            mode='100755' if p.stat().st_mode & 0o111 else '100644'
            digest=obj('blob',p.read_bytes())
        else: raise Exception(str(p))
        entries.append((p.name+('/' if mode=='40000' else ''), ('%s %s\0'%(mode,p.name)).encode()+digest))
    return obj('tree',b''.join(e for _,e in sorted(entries)))
src=Path(sys.argv[1])
print("Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679")
goal='0db52fa68e6b0c5b917c22bc6383325391a00610'
actual=git_tree(src).hex()
print('Expected source tree',goal)
print('Actual source tree',actual)
assert actual==goal
print('PASS')
for p in json.loads((src/'lake-manifest.json').read_text())['packages']:
    print('PACKAGE',p['name'],p['rev'],p['url'])
