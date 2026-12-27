from audit_new import *
rs=[json.loads(t) for t in P('RESULTS.jsonl').read_text().splitlines()]
rs=rs[30:]
assert len(rs)==6
top=rs[-1]['module']
assert top=='IU4102LockAllHeight'
previous='IU4102LockAllPatterns'
names=[]
for r in rs:
 assert r['imports']==[previous],r['module']
 previous=r['module']
 for k in ['source','object']: assert sha(r[k+'_path'])==r[k+'_sha256']
 for k in ['strict','kernel']: assert r[k]['rc']==0 and sha(r[k]['log'])==r[k]['log_sha256']
 names+=r['theorems']
inp='CheckEdges.lean'
with open(inp,'x') as f:
 print('import '+top+'\nset_option autoImplicit false\nset_option relaxedAutoImplicit false',file=f)
 for n in names:
  print('#check '+n+'\n#print axioms '+n,file=f)
 for n in ['CoveredEdge','EdgeCover','MarkedLinks','MarkedRefinement','FiniteSelection','BottomSelections']:
  print('#print IU4102.Native.'+n,file=f)
ac=run(strict+[inp],'logs/edges-check.log')
assert ac['rc']==0
log=P(ac['log']).read_text()
assert all(("'" + n + "' depends on axioms:" in log or "'"+n+"' does not depend on any axioms" in log) for n in names)
assert 'sorryAx' not in log
for m in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):
 assert set(x.strip() for x in m.split(',')) <= {'Classical.choice','Quot.sound','propext'},m
print(len(names),len(rs),flush=True)
fc=run(['leanchecker','--verbose','--fresh',top],'logs/edges-fresh.log')
assert fc['rc']==0
p=json.loads(P('Built.json').read_text())
assert p['LEAN_PATH']==os.environ['LEAN_PATH']
m={k:p[k] for k in ('lean','mathlib','mathlib_imported','cwd','LEAN_PATH','TMPDIR','LEAN_NUM_THREADS')}
m.update(parent_order=[['coherent-reindexing/IU4102-coherent-reindexing.zip','a814acabec93db4863d847800998293036bedeb33bff9c9a6381c2f2c1ada236',1,526],['IU4102-conditioned-object-receipts.zip','076fb873a8bc756f7ae078717b22a0a69defc96fd5641470b6b9c4c05d8690cf',527,527],['IU4102-operational-clash.tar.xz','5deebe630696a107340c7e5999e74f91fcad5a433ea4d140132115c83ca8b38d',528,542]],subsets=[['PAYLOAD.jsonl',543,557],['EDGES.jsonl',558,557+len(rs)]],note='Strict return code of the retained projection remains unspecified. Zero split. Simultaneous internal finite payload sections and true disagreement test cylinder selection on prepared triples for all patterns. The passing pair is a physical candidate matching marked bottom payloads and marked incident bits in arbitrary finite rank windows. Extension of the marks to the target chart cylinder and the global canonizer remain open.',theorems=len(names),checks=ac,input_sha256=sha(inp),fresh=fc)
with open('EDGES.jsonl','x') as f:
 for row in rs:print(json.dumps(row),file=f)
with open('Edges.json','x') as file:print(json.dumps(m,indent=2),file=file)

