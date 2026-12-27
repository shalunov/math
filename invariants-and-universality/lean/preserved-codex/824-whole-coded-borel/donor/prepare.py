from index import *
def raw(path):
 return subprocess.check_output(['git','-C',str(base/'public.git'),'show',pin+':'+path])
for m in missing:
 f=base/'src'/(m+'.lean')
 path=missing[m]
 try: data=raw(path)
 except subprocess.CalledProcessError: print(m,path,flush=True);continue
 if f.exists(): assert f.read_bytes()==data
 else: f.write_bytes(data)
 if blob(f)!=rows[m]["git_blob"] or sha(f)!=rows[m]["source_sha256"]:print('mismatch',m,flush=True)
print('sources',len(list((base/'src').glob('*.lean'))))
