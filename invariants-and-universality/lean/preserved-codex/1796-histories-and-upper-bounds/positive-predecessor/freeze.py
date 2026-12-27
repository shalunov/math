"""Record the actual Positive1796 build. Does not invoke the proof checker."""
from suppliers import P,cmd,sha,root,sources,rel,h,pin
import re,csv,hashlib
from pathlib import Path
def table(file,fields,seq):
    with P(file).open('x') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(fields.split())
        w.writerows(seq)
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def stat(p):return [p.stat().st_size,digest(p)]
def info(p):return [cmd('git','hash-object',str(p)),p.stat().st_size,len(p.read_bytes().splitlines()),sha(p)]
lean=P('@ORIGINAL_WORKSPACE_ROOT@/lean-4.35.0-linux')
leanrev='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
mathrev='56a005855ea17e0b0958f73ec801ae140b0a1679'
printed='6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
def ref(role,commit,relative,used,repo):
    blob=cmd('git','-C',str(repo),'rev-parse',commit+':'+relative)
    assert blob==cmd('git','hash-object',str(used))
    return [role,'shalunov/math',commit,relative,blob,*stat(used)]
base='invariants-and-universality/'
refs=[ref('printed-L5803-L5845',printed,base+'Source/Boundary-of-Universality.tex',P('@ORIGINAL_WORKSPACE_ROOT@/FixedCardinal/provenance/Boundary-of-Universality.tex'),'@ORIGINAL_WORKSPACE_ROOT@/source'),
      ref('ordinary-reference-only',pin,base+'lean/group/GroupUniversality.lean',P('@ORIGINAL_WORKSPACE_ROOT@/Embedding1796/Shkarin1796-Embedding/src/GroupUniversality.lean'),root),
      ref('donor-index',pin,str(h/'SOURCE-ORDER-DENSE-HULL.tsv'),root/h/'SOURCE-ORDER-DENSE-HULL.tsv',root)]
assert cmd('git','-C','@ORIGINAL_WORKSPACE_ROOT@/mathlib','rev-parse','HEAD')==mathrev
assert leanrev in cmd('lean','--version')
audit=P('logs/AuditPositive1796.log').read_text()
names=P('manifest/new-order.txt').read_text().split()
proof=names[:-1]
assert len(proof)==40
D=dict(re.findall('^Reachable (\\S+) imports (.*)$',audit,re.M))
deps={n:list(dict.fromkeys(x for x in s.split(',') if x and x!='Init')) for n,s in D.items()}
assert len(D)==2490
assert set(sources).issubset(D) and set(proof).issubset(D)
assert all('Mathlib' not in n for n in D)
seen=set()
def walk(m):
    if m in seen:return
    seen.add(m)
    for z in D[m].split(','):
        if z:walk(z)
walk('PositiveProducts1796')
assert set(sources).issubset(seen) and set(proof).issubset(seen)
core=set(D)-set(sources)-set(proof)
def core_rows():
    for m in sorted(core):
        sub=m.replace('.','/')
        s=lean/'src/lean'/(sub+'.lean')
        o=lean/'lib/lean'/(sub+'.olean')
        yield [m,'proof' if m in seen else 'audit-only',s.relative_to(lean),*stat(s),o.relative_to(lean),*stat(o),D[m]]
provider=[]
new=[]
checks=[]
allnames=list(sources)+names
ready=set()
for n in allnames:
    obj=P('objects')/(n+'.olean')
    log=P('logs')/(n+'.log')
    c=log.read_text()
    assert c.endswith('exit 0\n') and not re.search('warning:|error:|declaration uses ',c)
    assert c.startswith('+ lean --trust=0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o ')
    ker=P('logs')/(n+'.kernel')
    if n in sources:
        r=sources[n]
        p=root/rel(r)
        meta=info(p)
        assert meta[0]==r['git_blob'] and meta[-1]==r['source_sha256'] and str(meta[1])==r['bytes']
        assert sha(obj)==r['actual_local_object_sha256']
        assert ','.join(deps[n])==r['direct_imports'] and set(deps[n])<=ready
        provider.append([n,pin,rel(r),r['commit'],*meta,obj,*stat(obj),log,sha(log),0,r['direct_imports']])
        ready.add(n)
        continue
    p=P('src')/(n+'.lean')
    body=p.read_text()
    imports=re.findall(r'^import (\S+)',body,re.M)
    if n in proof: assert imports==deps[n] and set(imports)<=ready
    assert not re.search(r'\b(sorry|admit|unsafe|axiom|opaque|partial|extern|implemented_by|native_decide)\b',body) if n in proof else True
    assert ker.read_text().splitlines()==['+ leanchecker -v '+n,'replaying '+n,'exit 0']
    ready.add(n)
    new.append([n,'proof' if n in proof else 'audit',p,*info(p),obj,*stat(obj),','.join(imports)])
    checks.append([n,sha(p),sha(obj),log,*stat(log),0,ker,*stat(ker),0])
theorems=P('manifest/theorems.txt').read_text().split()
axs=[(j,s) for j,s in enumerate(audit.splitlines(),1) if s.startswith("'IU1796.Ground.") and 'depend' in s]
assert len(axs)==len(theorems)==160
for name,(_,ax) in zip(theorems,axs):assert ax.startswith("'"+name+"'")
assert 'Trust level 0\n' in audit and 'Axiom audit passed on 363 new declarations across 40 modules' in audit
assert 'sorryAx' not in audit
table('manifest/public-inputs.tsv','role repository commit path git_blob bytes sha256',refs)
table('manifest/providers.tsv','module replay_commit path historical_commit_or_dash git_blob bytes lines source_sha256 local_object object_bytes object_sha256 strict_log log_sha256 exit direct_imports',provider)
table('manifest/new-source.tsv','module kind path git_blob bytes lines source_sha256 local_object object_bytes object_sha256 direct_imports',new)
table('receipts/checks.tsv','module source_sha256 object_sha256 strict_log strict_bytes strict_sha256 strict_exit kernel_log kernel_bytes kernel_sha256 kernel_exit',checks)
table('receipts/axioms.tsv','theorem audit_log_line verbatim_result',[[n,i,s] for n,(i,s) in zip(theorems,axs)])
table('manifest/stock-lean.tsv','module reach source bytes source_sha256 object object_bytes object_sha256 direct_imports_as_reported',core_rows())
table('manifest/versions.tsv','package commit role', [['leanprover/lean4',leanrev,'4.35.0 linux x86_64'],['leanprover-community/mathlib4',mathrev,'warm pin, no imports'],['shalunov/math',pin,'immutable public module closure']])
table('manifest/toolchain.tsv','path bytes sha256',[[n,*stat(lean/n)] for n in ['bin/lean','bin/leanchecker','lib/lean/libleanshared.so']])
print(len(provider),'providers with identical original object digests')
print(len(new),'new files',sum(r[4] for r in new),'bytes',sum(r[5] for r in new),'lines')
print(len(core),'stock modules incl',len(core & seen),'in proof graph')
print(len(axs),'printed axiom results',len(checks),'strict + named kernel pairs')
