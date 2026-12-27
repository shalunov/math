import hashlib,zipfile,os
from pathlib import Path
def sha(data):return hashlib.sha256(data).hexdigest()
def files(name):return sorted(str(x) for x in Path(name).rglob('*') if x.is_file())
def manifest(d):return ''.join(sha(d[k])+'  '+k+'\n' for k in sorted(d)).encode()
portable=files('src')+files('evidence')+['README.md','env.sh','verify.sh','audit.py','validate.py','package.py']
assert len(files('src'))==7 and len(files('evidence'))==39
allfiles={k:Path(k).read_bytes() for k in portable+files('out')}
assert all(k.endswith(('.ilean','.olean','.c','.o')) for k in files('out')) and len(files('out'))==28
index=manifest(allfiles)
Path('SHA256SUMS').write_bytes(index)
d={k:allfiles[k] for k in portable}
d['SHA256SUMS']=index
d['MEMBERS.sha256']=manifest(d)
name='IU-13b4-all-set-sharp-ad055bd296ef-V0.zip'
with zipfile.ZipFile(name,'x') as z:
 for k in sorted(d):
  i=zipfile.ZipInfo(k,date_time=(1980,1,1,0,0,0))
  i.create_system=3
  i.external_attr=0o100644<<16
  z.writestr(i,d[k],compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(name) as z:
 assert z.namelist()==sorted(d) and z.testzip() is None
 assert all(z.read(k)==v for k,v in d.items())
assert not os.listxattr(name)
print(name,len(d),Path(name).stat().st_size,sha(Path(name).read_bytes()))
print('SHA256SUMS',len(allfiles),sha(index),'MEMBERS.sha256',len(d)-1,sha(d['MEMBERS.sha256']))
