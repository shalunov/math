import json,sys,pathlib,concurrent.futures as cf,time,os,subprocess,hashlib
jobs=json.load(open("providers.json"))
specs={r[0]:r for r in jobs}
need=set()
def mark(m):
 if m in need or m not in specs:return
 need.add(m)
 for p in specs[m][-1]:mark(p)
for t in sys.argv[1:]:mark(t)
print('needed',len(need),flush=True)
done={m for m in need if pathlib.Path('out/'+m+'.olean').is_file()}
busy={}
def build(m):
 p=pathlib.Path('public/'+m+'.lean')
 assert hashlib.sha256(p.read_bytes()).hexdigest()==specs[m][3]
 start=time.time()
 with open('base-logs/'+m+'.log','w') as log:
  r=subprocess.run(['lean','--trust=0','-j1','-R','public','-o','out/'+m+'.olean',str(p)],stdout=log,stderr=log)
 if r.returncode:
  print('IMPORT ERROR',m,r.returncode,flush=True)
  raise RuntimeError(m)
 return m,round(time.time()-start,2)
with cf.ThreadPoolExecutor(4) as t:
 while need-done:
  ready=[m for m in specs if m in need-done and m not in busy.values() and (set(specs[m][-1])&need)<=done]
  for m in ready[:4-len(busy)]: busy[t.submit(build,m)]=m
  assert busy,need-done
  for fut in cf.wait(busy,return_when=cf.FIRST_COMPLETED).done:
   m,s=fut.result();busy.pop(fut);done.add(m);print(len(done),m,s,flush=True)
