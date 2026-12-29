"""Check the compiled Mathlib checkout's Lean sources against the pinned tarball."""
import hashlib,sys,tarfile
from pathlib import Path
rev='56a005855ea17e0b0958f73ec801ae140b0a1679'
root=Path('deps/mathlib')
def relevant(name):
 return name in ['Mathlib.lean','lean-toolchain','lake-manifest.json','lakefile.lean'] or (
       name.startswith('Mathlib/') and name.endswith('.lean'))
files={p.relative_to(root).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
       for p in [root/'Mathlib.lean',root/'lean-toolchain',root/'lake-manifest.json',root/'lakefile.lean',
                 *(root/'Mathlib').rglob('*.lean')]}
if len(sys.argv)>1:
 checked=set()
 with tarfile.open(sys.argv[1],'r:gz') as src:
  for obj in src:
   prefix,_,path=obj.name.partition('/')
   assert prefix=='mathlib4-'+rev
   if not relevant(path): continue
   assert src.extractfile(obj).read()==(root/path).read_bytes(),path
   checked.add(path)
 assert checked==set(files)
print('Mathlib',rev,len(files),'source and configuration files')
print('SHA-256 of sorted sha256sum lines relative to Mathlib root')
print(hashlib.sha256(''.join(f'{files[k]}  {k}\n' for k in sorted(files)).encode()).hexdigest())
