import os,hashlib,pathlib,subprocess,concurrent.futures
def go(t):
 name,path,b,h=t.split('\t')
 p=pathlib.Path("public")/(name+'.lean')
 data=p.read_bytes() if p.exists() else subprocess.check_output(['curl','-fsSL','--retry','2','https://raw.githubusercontent.com/shalunov/math/'+os.environ['UPREF']+'/'+path])
 assert hashlib.sha256(data).hexdigest()==h and hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()==b
 if not p.exists():p.write_bytes(data)
 return name
with concurrent.futures.ThreadPoolExecutor(6) as ex:
 print(len(list(ex.map(go,open('order.tsv').read().splitlines()[1:]))))
