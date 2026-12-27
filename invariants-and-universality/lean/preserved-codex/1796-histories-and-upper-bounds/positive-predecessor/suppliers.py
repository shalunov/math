from pathlib import Path as P
import csv,os,sys,hashlib,subprocess,re
def cmd(*args):return subprocess.check_output(args,text=True).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def table(p):return list(csv.DictReader(p.open(),delimiter='\t'))
pin='cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af'
root=P('donor')
d=P('invariants-and-universality/lean/preserved-codex')
h=d/'16411-dense-subgroup-hull'
rows=table(root/h/'SOURCE-ORDER-DENSE-HULL.tsv')
sources={r['module']:r for r in rows}
def rel(r):return P(r['provider_path']) if r['commit']!='-' else h/r['provider_path']
if __name__=='__main__':
 assert len(sources)==len(rows)
 paths=[]
 for r in rows:
  p=rel(r)
  assert cmd('git','-C',root,'rev-parse',pin+':'+str(p))==r['git_blob'],p
  paths.append(p)
 subprocess.run(['git','-C',root,'restore','--source='+pin,'--worktree','--',*paths],check=True)
 for p,r in zip(paths,rows):
  assert sha(root/p)==r['source_sha256'],p
  assert cmd('git','hash-object',root/p)==r['git_blob'],p
  print(r['module'],(root/p).parent)
