import pathlib,concurrent.futures,os,subprocess,sys,shutil,time
rows={s.split('\t')[0]:[x for x in s.split('\t')[1].split(',') if x] for s in pathlib.Path('imports/direct.tsv').read_text().splitlines()}
ok={m for m in rows if pathlib.Path('obj',m+'.olean').exists()}
todo=set(rows)-ok
os.environ['LEAN_PATH']=str(pathlib.Path('obj').absolute())
env=os.environ.copy()
def run(m):
 with open(f'imports/{m}.import-compile','w') as f:
  p=subprocess.run(['lean','-t1','-DautoImplicit=false','-DwarningAsError=true','-o',f'obj/{m}.olean',f'src/{m}.lean'],stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,env=env)
  f.write(f'\nImport compile only; compiler exit {p.returncode}\n')
 return m,p.returncode
n=0
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 pending={}
 while todo or pending:
  for m in rows:
   if len(pending)>=3:break
   if m in todo and all(c in ok for c in rows[m]):
    todo.remove(m);pending[pool.submit(run,m)]=m
  assert pending, 'dependency job stuck'
  done,_=concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)
  for f in done:
   m,ret=f.result();del pending[f]
   if ret:
    print('first import compile failure',m,ret,flush=True)
    print(pathlib.Path(f'imports/{m}.import-compile').read_text()[-2000:],flush=True)
    sys.exit(1)
   ok.add(m);n+=1
   if n%10==0 or m=='RelativeZFC824':print(n,len(rows),m,flush=True)
  if shutil.disk_usage('.').free < 105*1024**2:
   print('space gate, stopping before next import build',flush=True);sys.exit(1)
