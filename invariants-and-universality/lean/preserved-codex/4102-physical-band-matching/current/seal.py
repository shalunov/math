from audit import *
rs=[json.loads(t) for t in P('RESULTS.jsonl').read_text().splitlines()]
idx=int(sys.argv[1]); label=sys.argv[2]
top=rs[-1]['module']
assert top=='IU4102Match'+label
previous=rs[idx-1]['module'] if idx else 'IU4102LockAllHeight'
names=[]
for r in rs[idx:]:
 assert r['imports']==[previous],r['module']
 previous=r['module']
 for k in ['source','object']: assert sha(r[k+'_path'])==r[k+'_sha256']
 for k in ['strict','kernel']: assert r[k]['rc']==0 and sha(r[k]['log'])==r[k]['log_sha256']
 names+=r['theorems']
inp='Check'+label+'.lean'
with open(inp,'x') as f:
 print('import '+top+'\nset_option autoImplicit false\nset_option relaxedAutoImplicit false',file=f)
 for n in names:
  print('#check '+n+'\n#print axioms '+n,file=f)
 for n in sys.argv[3:]:
  print('#print IU4102.Native.'+n,file=f)
ac=run(strict+[inp],'logs/'+label+'-check.log')
assert ac['rc']==0
log=P(ac['log']).read_text()
assert all(("'" + n + "' depends on axioms:" in log or "'"+n+"' does not depend on any axioms" in log) for n in names)
assert 'sorryAx' not in log
for m in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):
 assert set(x.strip() for x in m.split(',')) <= {'Classical.choice','Quot.sound','propext'},m
print(len(names),len(rs),flush=True)
fc=run(['leanchecker','--verbose','--fresh',top],'logs/'+label+'-fresh.log')
assert fc['rc']==0
p=json.loads(P('../Built.json').read_text())
assert p['LEAN_PATH']+':'+str(P.cwd()/'obj')==os.environ['LEAN_PATH']
m={k:p[k] for k in ('lean','mathlib','mathlib_imported','LEAN_NUM_THREADS')}
m.update(cwd=str(P.cwd()),LEAN_PATH=os.environ['LEAN_PATH'],TMPDIR=os.environ['TMPDIR'],parent_order=[['coherent-reindexing/IU4102-coherent-reindexing.zip','a814acabec93db4863d847800998293036bedeb33bff9c9a6381c2f2c1ada236',1,526],['IU4102-conditioned-object-receipts.zip','076fb873a8bc756f7ae078717b22a0a69defc96fd5641470b6b9c4c05d8690cf',527,527],['IU4102-operational-clash.tar.xz','5deebe630696a107340c7e5999e74f91fcad5a433ea4d140132115c83ca8b38d',528,542],['IU4102-bottom-payload-selection-20261227.zip','8a780436adf7e7c83e6ee4a726db053141d713ea9afdb1ca64b5ea960dff4a49',543,563]],new_order=['RESULTS.jsonl',564,563+len(rs)],note="Retained projection donor original strict return code remains unspecified. New records only. Independent physical realization, zero split, heights 2 and 3. No assumption of the whole result.",theorems=len(names),checks=ac,input=inp,input_sha256=sha(inp),fresh=fc,range_start=564+idx)
with open(label+'.json','x') as file:print(json.dumps(m,indent=2),file=file)
