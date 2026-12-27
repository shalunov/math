from pathlib import Path
import hashlib,csv,subprocess
run=False
for r in csv.DictReader(Path('pin/821receipt.tsv').open(),delimiter='\t'):
 m=r['module']
 if m=='J821Thin':run=True
 if not run:continue
 src=Path('providers')/(m+'.lean')
 raw=src.read_bytes()
 assert hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()==r['git_blob']
 assert hashlib.sha256(raw).hexdigest()==r['source_sha256']
 obj='obj/'+m+'.olean'
 if not Path(obj).exists():
  cmd=['lean','-t0','-j2','-DwarningAsError=true','-R','providers','-o',obj,str(src)]
  p=subprocess.run(cmd,capture_output=True)
  (Path('logs')/(m+'.log')).write_bytes((' '.join(cmd)+'\n').encode()+p.stdout+p.stderr+('exit %d\n'%p.returncode).encode())
  assert p.returncode==0,m
 if m=='J821Residual':break
