"""Read-only closure check in the original lane. Does not invoke Lean."""
from verify import *
from ast import literal_eval
def review():
    assert __debug__
    pooled()
    data=json.loads((log/'manifest.json').read_text())
    assert data['verification_sha256']==sha(w/'verify.py') and data['pooled_sha256']==sha(w/'pooled.py')
    assert data['prior_manifests']=={str(f):d for f,d in prior.items()}
    assert data['public_imports']==pins
    assert data['entry']==entry and data['endpoint']==endpoint and data['flags']==flags
    assert data['LEAN_PATH']==env['LEAN_PATH']
    for k in 'lean compiler_sha256 checker_sha256 mathlib source_commit paper_git_blob source_sha256 cohen_commit cohen_blob cohen_source_sha256 mathlib_manifest_sha256'.split():
        assert data[k]==retained[k]
    assert {f.name:sha(f) for f in log.iterdir() if f.name!='manifest.json'}==data['receipts_sha256']
    def get(f):
        s=(log/f).read_text()
        pre,cmd,tail=s.split('\n',2)
        assert pre=='LEAN_PATH='+env['LEAN_PATH'] and cmd.startswith('$ [')
        assert tail.endswith('\nexit 0\n')
        return literal_eval(cmd[2:]),tail.removesuffix('\nexit 0\n')
    assert get('retained-before.log')==get('retained-after.log')
    pre=P(get('prefix.txt')[1].strip())/'lib/lean/Init.olean'
    done={'Init':pre,'Relative824':r/'checked/obj/Relative824.olean'}
    for m,f in done.items():assert sha(f)==old[m]
    fs=set(src.glob('*.lean'))
    osrc=set(obj.glob('*.olean'))
    th,df=[],[]
    for e in data['modules']:
        m=e['module']
        assert m not in old and m not in done
        f,o=src/(m+'.lean'),obj/(m+'.olean')
        fs.remove(f)
        osrc.remove(o)
        assert sha(f)==e['source_sha256'] and blob(f)==e['source_git_blob'] and sha(o)==e['object_sha256']
        assert str(f)==e['source'] and str(o)==e['object'] and f.stat().st_size==e['bytes']
        code=f.read_text()
        a1,b1=names_of(code)
        assert a1==e['theorems'] and b1==e['definitions']
        th+=a1
        df+=b1
        imp={'Init',*re.findall(r'^import (\w+)$',code,re.M)}
        assert {i:sha(done[i]) for i in imp}==e['imports']
        cmd,res=get(m+'.deps.log')
        assert cmd==['lean','--deps','-R',str(src),str(f)]
        assert {P(x).resolve() for x in res.splitlines()}=={done[i].resolve() for i in imp}
        assert get(m+'.compiler.log')==(flags+['-R',str(src),'-o',str(o),str(f)],'')
        assert get(m+'.kernel.log')==(['leanchecker','-v',m],'replaying '+m+'\n')
        done[m]=o
    assert not fs and not osrc and entry in done and endpoint in th
    assert len(set(th+df))==len(th+df)
    for a1 in ('Types','Endpoint','Axioms'):
        assert get(a1+'.log')[0]==flags+[str(log/(a1+'.lean'))]
        assert (log/(a1+'.lean')).read_text().startswith('import '+entry+'\n')
    assert ax_status(get('Axioms.log')[1],th+df)==data['axioms']
    assert ax_status(get('Endpoint.log')[1],[endpoint])==data['axioms']
    print('Checked all',len(data['modules']),'new modules,',len(th),'theorems and',len(df),'definitions.')
    print(endpoint,sha(log/'manifest.json'))
if __name__=='__main__':review()
