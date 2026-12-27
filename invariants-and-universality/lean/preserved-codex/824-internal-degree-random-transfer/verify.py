"""Independent new-source build. Outputs go only into a fresh checked directory."""
import os, shutil
from pooled import *
assert __debug__
src=w/'src'
out=w/'checked'
obj=out/'obj'
log=out/'receipts'
entry='Degree824'
endpoint='Brief824.Degree.degree_random_transfer'
flags=['lean','-t0','-j1','-DwarningAsError=true']
env=dict(os.environ,LEAN_PATH=f"{obj}:"+retained['LEAN_PATH'],LEAN_NUM_THREADS='1')
def run(args,f):
    assert not (log/f).exists()
    k=subprocess.run(args,capture_output=True,env=env,text=True)
    (log/f).write_text('LEAN_PATH='+env['LEAN_PATH']+'\n$ '+repr(args)+'\n'+k.stdout+k.stderr+'\nexit '+str(k.returncode)+'\n')
    if k.returncode: print(f,(k.stdout+k.stderr)[-1800:],flush=True)
    k.check_returncode()
    return k.stdout
def names_of(data):
    th,defs,ns=[],[],[]
    for ln in data.splitlines():
        if ln.startswith('namespace '): ns.append(ln.split()[1])
        if ln.startswith('end '): assert ns.pop()==ln.split()[1]
        m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|abbrev|structure) (\S+)',ln)
        if m:
            assert ns and ns[0]=='Brief824.Degree'
            (th if m[1] in ('theorem','lemma') else defs).append('.'.join([*ns,m[2]]))
    assert not ns and th+defs
    return th,defs
def ax_status(s,names):
    uses=set()
    for n in names:
        match=re.search("^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",s,re.M)
        assert match,n
        uses.update(x for x in (match.group(1) or '').split(', ') if x)
    assert uses<={'propext','Classical.choice.{u}','Quot.sound.{u}'},uses
    return sorted(uses)
def check_all():
    obj.mkdir(parents=True)
    log.mkdir()
    warm=run([sys.executable,'-B',str(w/'pooled.py')],'retained-before.log')
    lean=run(['lean','--version'],'version.txt').strip()
    assert lean==orig['lean']==retained['lean']
    root=P(run(['lean','--print-prefix'],'prefix.txt').strip())
    for tool,key in [('lean','compiler_sha256'),('leanchecker','checker_sha256')]:
        assert sha(shutil.which(tool))==orig[key]==retained[key]
    tex='invariants-and-universality/Source/InvariantChoice.tex'
    raw=subprocess.check_output(['git','-C','original-workspace/math','show',retained['source_commit']+':'+tex])
    assert (b/'book'/tex).read_bytes()==raw and sha(b/'book'/tex)==retained['source_sha256']
    assert sha(book/'lean/lake-manifest.json')==orig['mathlib_manifest_sha256']
    done={'Init':root/'lib/lean/Init.olean','Relative824':r/'checked/obj/Relative824.olean'}
    for m,f in done.items():assert sha(f)==old[m]
    files={f.stem:f for f in src.glob('*.lean')}
    entries=[]
    names=[]
    defs=[]
    def check(m):
        if m in done:return
        assert m not in old
        f=files[m]
        initial=sha(f)
        data=f.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',data),m
        assert 'set_option autoImplicit false' in data and 'set_option warningAsError true' in data
        imports=re.findall(r'^import (\w+)$',data,re.M)
        assert len(imports)==1
        check(imports[0])
        expected={'Init',*imports}
        th,df=names_of(data)
        names.extend(th)
        defs.extend(df)
        deps=run(['lean','--deps','-R',str(src),str(f)],m+'.deps.log')
        assert {P(x).resolve() for x in deps.splitlines()}=={done[i].resolve() for i in expected}
        o=obj/(m+'.olean')
        assert not run(flags+['-R',str(src),'-o',str(o),str(f)],m+'.compiler.log').strip()
        assert run(['leanchecker','-v',m],m+'.kernel.log').strip()=='replaying '+m
        assert sha(f)==initial
        done[m]=o
        entries.append(dict(module=m,source=str(f),source_sha256=initial,source_git_blob=blob(f),bytes=f.stat().st_size,
            object=str(o),object_sha256=sha(o),imports={i:sha(done[i]) for i in sorted(expected)},theorems=th,definitions=df))
        print(m,len(th),len(df),'checked',flush=True)
    check(entry)
    assert set(done)=={'Init','Relative824',*files}
    assert len(set(names+defs))==len(names+defs) and endpoint in names
    def audit(label,text):
        f=log/(label+'.lean')
        f.write_text('import '+entry+'\nset_option autoImplicit false\nset_option warningAsError true\nset_option pp.fullNames true\nset_option pp.universes true\nset_option pp.deepTerms true\n'+text)
        return run(flags+[str(f)],label+'.log')
    uses=ax_status(audit('Axioms',''.join('#print axioms '+n+'\n' for n in names+defs)),names+defs)
    endpoints=['run_unique','reducibility','intersection','ranked','readback','across_ranks','event_reading','internal_order','class_graph','class_order','countable_sup','simultaneous_agreement','bit_names','boolean_evaluation','forcing_iff','random_test','selection_iff','stable_selection','positive_failure','candidate_names','nontrivial','relative_payoff','principal_absolute','function_step','ordinary_payoff','degree_random_transfer']
    existing=['ZF','Inner','real','code','eval','I','cone','ideal','tle','codedMap','Corollary824','represented',
        'Word.allBasic','Game.wins','Game.chooses','Game.counter','Game.rankedSearch','Tree.projection','Rank.ranking']
    heads=['internal_transfer','ideal_transfer','Game.coded_selector_transfer','Relative.real_code_inner_model']
    audit('Types', ''.join('#print Brief824.'+n+'\n' for n in existing)+
          ''.join('#check Brief824.'+n+'\n' for n in heads)+
          ''.join('#print '+n+'\n' for n in defs)+''.join('#check '+n+'\n' for n in names))
    literal=audit('Endpoint','set_option pp.explicit true\nset_option pp.proofs true\nset_option pp.maxSteps 4000000\n'+
          ''.join('#check Brief824.Degree.'+n+'\n' for n in endpoints)+''.join('#print Brief824.Degree.'+n+'\n' for n in ['relativeStep','functionStep','insideStep','acrossCones','degreeSearch','absoluteness','across','equivalent','classes','randomCalculus','candidates','decides','counterValues','possible','forcesTest','booleanGraph','condition','coinNull','smallOpen','packs'])+'#print '+endpoint+'\n#print axioms '+endpoint+'\n')
    assert ax_status(literal,[endpoint])==uses
    for e in entries:
        assert sha(e['source'])==e['source_sha256'] and sha(e['object'])==e['object_sha256']
        for k,v in e['imports'].items(): assert sha(done[k])==v
    assert run([sys.executable,'-B',str(w/'pooled.py')],'retained-after.log')==warm
    summary=f"{len(entries)} new modules. {len(names)} theorems. {len(defs)} definitions and abbreviations. {sum(e['bytes'] for e in entries)} bytes of new Lean source. Standard axioms {uses}.\nAbsolute degree tests and ranks, internal coin event quotient, Boolean evaluation, reading and transfer of supplied names only. Neither clause of the corollary has been proved.\n"
    (log/'summary.txt').write_text(summary)
    manifest={k:retained[k] for k in ['lean','compiler_sha256','checker_sha256','mathlib','source_commit','paper_git_blob','source_bytes','source_sha256','cohen_commit','cohen_blob','cohen_source_sha256']}
    manifest.update(entry=entry,endpoint=endpoint,flags=flags,LEAN_PATH=env['LEAN_PATH'],
        mathlib_manifest_sha256=orig['mathlib_manifest_sha256'],prior_manifests={str(f):d for f,d in prior.items()},
        modules=entries,axioms=uses,public_imports=pins,verification_sha256=sha(P(__file__)),pooled_sha256=sha(w/'pooled.py'),
        receipts_sha256={f.name:sha(f) for f in sorted(log.iterdir())})
    (log/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(summary,sha(log/'manifest.json'))
if __name__=='__main__':check_all()
