from pathlib import Path
import csv,hashlib,re
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(('blob %d\0'%len(b)).encode()+b).hexdigest()
rows=list(csv.DictReader(open('imports.tsv'),delimiter='\t'))
objects=dict(l.split('\t') for l in Path('objects.tsv').read_text().splitlines()[1:])
checked={'Init'}
for r in rows:
 m=r['module']
 assert set(r['imports'].split(','))<=checked and m not in checked
 checked.add(m)
assert checked==set(objects)|{'Init'} and len(rows)==321
log=Path('logs/run.log').read_text()
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in log
assert log.endswith('fresh import exit 0\n')
name='IU4103.simultaneousAttainment'
assert "'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in Path('logs/fresh.log').read_text()
assert "'"+name+"' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]" in Path('logs/IU4103SimultaneousAttainmentAudit.strict.log').read_text()
with open('RESULTS.tsv','w') as f:
 print('module\tsource_path\tsource_bytes\tsource_git\tsource_sha256\timports\tobject_sha256\tstrict_log\tstrict_rc\tstrict_sha256\tkernel_log\tkernel_rc\tkernel_sha256',file=f)
 for m in ['IU4103SimultaneousAttainment','IU4103SimultaneousAttainmentAudit']:
  src=Path('src')/(m+'.lean')
  b=src.read_bytes()
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',src.read_text())
  assert sha(b)+'  '+str(src) in log
  obj=re.search(r'([a-f0-9]{64})  obj/'+m+r'\.olean',log).group(1)
  imp=re.findall(r'^import (\w+)',src.read_text(),re.M)
  assert set(imp)<=checked
  checked.add(m)
  vals=[m,str(src),str(len(b)),git(b),sha(b),','.join(imp),obj]
  for key in ('strict','kernel'):
   assert key+' exit 0 '+m+'\n' in log
   p=Path('logs')/(m+'.'+key+'.log')
   if key=='kernel': assert p.read_text()=='replaying '+m+'\n'
   vals.extend([str(p),'0',sha(p.read_bytes())])
  print(*vals,sep='\t',file=f)
print('IU4103.simultaneousAttainment verified from both native records')
