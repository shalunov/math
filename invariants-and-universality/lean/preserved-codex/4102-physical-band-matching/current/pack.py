from audit import *
import zipfile
from collections import Counter
name='IU4102-physical-fusion-typed-charts-bands-20261227.zip'
hand=P('@ORIGINAL_TMP_ROOT@/iu622-publisher-handoff.HmmWJLyk/IU4102-handoff-20261226')
def avail(path):
 s=os.statvfs(path)
 return s.f_frsize*s.f_bavail
rs=[json.loads(s) for s in P('RESULTS.jsonl').read_text().splitlines()]
assert len(rs)==75
prev='IU4102LockAllHeight'
pred=json.loads(P('../Built.json').read_text())
assert pred['LEAN_PATH']+':'+str(P.cwd()/'obj')==os.environ['LEAN_PATH']
assert sha('../obj/IU4102FusionConditioned.olean')=='f8d4443dd11132ffb3ebd285e99ebe59e955f5ca19b9235ef0857da40bd193fc'
assert sha('../obj/'+prev+'.olean')=='aec1de946ae83cca5b60d16ef6fc9cf9280c0fde2af3296e726062cea1ef271f'
for k in ['lean_binary','checker_binary']:assert sha(pred[k]['path'])==pred[k]['sha256']
members=['RESULTS.jsonl','audit.py','seal.py','pack.py']
def receipt(rec):
 assert rec['rc']==0 and sha(rec['log'])==rec['log_sha256']
 members.append(rec['log'])
ordered=[]
for ix,r in enumerate(rs,564):
 b=P(r['source_path']).read_bytes()
 assert b.endswith(b'\n') and len(b)==r['source_bytes']
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['source_git']
 for field in ('source','object'):
  assert sha(r[field+'_path'])==r[field+'_sha256']
 assert r['imports']==[prev]==re.findall(r'^import (\w+)',b.decode(),re.M)
 prev=r['module']
 assert r['strict']['command']==strict+['--root=src','-o',r['object_path'],r['source_path']]
 assert r['kernel']['command']==['leanchecker','--verbose',prev]
 assert P(r['strict']['log']).stat().st_size==0
 assert P(r['kernel']['log']).read_text().strip()=='replaying '+prev
 members.append(r['source_path'])
 for k in ['strict','kernel']:receipt(r[k])
 ordered.append([ix,prev,*r['imports'],r['source_git'],r['source_sha256'],r['object_sha256']])
names=[];allAx=Counter()
q=['Observer','Endpoint','Physical','AllHeights']
for label in q:
 a=json.loads(P(label+'.json').read_text())
 assert a['LEAN_PATH']==os.environ['LEAN_PATH']
 assert a['range_start']=={'Observer':564,'Endpoint':583,'Physical':599,'AllHeights':627}[label]
 assert sha(a['input'])==a['input_sha256']
 receipt(a['checks']);receipt(a['fresh'])
 members.extend((label+'.json',a['input']))
 ts=[t for rec in rs[a['range_start']-564:a['new_order'][2]-563] for t in rec['theorems']]
 assert a['theorems']==len(ts)
 check=P(a['checks']['log']).read_text()
 assert all('#print axioms '+t+'\n' in P(a['input']).read_text() for t in ts)
 assert 'sorryAx' not in check and 'error:' not in check
 assert len(ts)==check.count("' depends on axioms:")+check.count("' does not depend on any axioms")
 for x in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',check): allAx.update(t.strip() for t in x.split(','))
 assert a['fresh']['command']==['leanchecker','--verbose','--fresh','IU4102Match'+label]
 names+=ts
assert set(allAx)<=set(('propext','Classical.choice','Quot.sound'))
assert len(names)==len(set(names))==180
assert set(members)==set([str(p) for p in P('logs').glob('*.log')]+[str(p) for p in P('src').glob('*.lean')]+['RESULTS.jsonl','audit.py','seal.py','pack.py']+[l+'.json' for l in q]+['Check'+l+'.lean' for l in q])
manifest={
 'scope':'4.10.2, genuinely new partial matching results. No proof of IU4102.statement.',
 'manuscript':['6fcbf322f7427c66d562949b1380a8b2cf5c36c9','invariants-and-universality/Source/transfinite.tex','fc454b516fbc30a9249f198e884834b05e649cd6'],
 'retained_orders':a['parent_order'],'entry':['IU4102LockAllHeight','fdd918b14ac1156caa0b59c6d783d5a8ae72de86',sha('../obj/IU4102LockAllHeight.olean')],
 'conditioned_object_sha256':sha('../obj/IU4102FusionConditioned.olean'),
 'retained_projection_strict_rc':'','order_fields':['ordinal','module','import','source_git','source_sha256','object_sha256'],
 'order':ordered, 'results':'RESULTS.jsonl', 'audit_ranges':[l+'.json' for l in q],
 'toolchain':{k:pred[k] for k in ('lean','lean_binary','checker_binary','mathlib','mathlib_imported')},
 'strict_named_pairs':len(rs),'fresh_endpoints':len(q),'audited_theorems':len(names),'axioms':sorted(allAx),
 'endpoint':'IU4102.Native.allHeightBandMatching',
 'verified':['Genuine outer physical window realization, including forward and inverse requests, and outer MeetsByIndex at split zero in heights 2 and 3.',
 'OpenTypedChart on the entire typed range. For each frozen wing at split zero, an actual real test avoiding every reindexing.',
 'Finite ancestor-closed matching of all nonincident lower and all upper bits in fixed finite neighbor sets over fresh middle members. Separate adjacent MeetsByIndex for BandTests at every nonfinal rank.',
 'BandTriangle gives ReachesThree for countable preselected payload omissions plus BandTests on both adjacent boards and the actual independent test at split zero in heights 2 and 3.'],
 'open':'For arbitrary prescribed full adjacent RealTests before choosing the triple, produce both JointService witnesses and outer MeetsByIndex on one triple. Passage alone does not give that outer witness. PairRecoding and Simultaneous remain open. The final ladder, CutPullback and bounds receiver remains conditional.',
 'bytes_note':'No predecessor files or objects repackaged. Original emitted object identities and all successful new strict and named logs included. Original projection strict exit unavailable.'}
with open('MANIFEST.json','x') as f:print(json.dumps(manifest,indent=2,ensure_ascii=False),file=f)
members.append('MANIFEST.json')
with open('SHA256SUMS','x') as f:
 for p in members: print(sha(p)+'  '+p,file=f)
members.append('SHA256SUMS')
assert len(members)==len(set(members))
if avail(hand)>sum(P(p).stat().st_size for p in members)+1048576:
 outdir=hand/'matching-20261227'
 outdir.mkdir()
 out=outdir/name
else:
 out=P.cwd()/name
with zipfile.ZipFile(out,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p in members:z.write(p,p)
with out.open('rb') as f:os.fsync(f.fileno())
with zipfile.ZipFile(out,'r') as z:
 assert z.testzip() is None and z.namelist()==members
 for p in members:assert z.read(p)==P(p).read_bytes()
print(json.dumps(dict(path=str(out),size=out.stat().st_size,sha256=sha(out),source_bytes=sum(r['source_bytes'] for r in rs),entries=len(members),axioms=allAx,endpoint=ordered[-1],remaining_shared=avail(hand),modules=len(rs),theorems=len(names))))
