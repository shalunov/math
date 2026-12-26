#!/usr/bin/env python3
"""Verify pinned public inputs, then check only the new modules."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os, sys, json, subprocess as sp, tempfile, shutil, argparse
root=Path(__file__).resolve().parent
src=root/'src'
PIN='71352c78ab42e428b256e842d20e8d7b39210fb0'
PRINT='6fcbf322f7427c66d562949b1380a8b2cf5c36c9'
BOOK='3405598aa5649ec089a6998847d2ebdaf4b58f4c'
MATH='56a005855ea17e0b0958f73ec801ae140b0a1679'
LEAN='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
FLAGS=['--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
audit='AuditSpectrum16412'
new=(root/'modules.txt').read_text().splitlines()
def digest(p):return sha256(p.read_bytes()).hexdigest()
def require(b,msg):
    if not b: raise RuntimeError(msg)
def run(c,d=root,env=None):
    r=sp.run(c,cwd=d,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    if r.returncode:raise RuntimeError(str(c)+' '+str(r.returncode)+' '+r.stdout[:2000])
    return r.stdout
def git(d,*args):return run(['git',*args],d).strip()
def write(p,lines):p.write_text(''.join(x+'\n' for x in lines))
def go(args,tmp):
    out=args.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    require(not any(out.iterdir()),'use a new receipt directory')
    obj=tmp/'obj'
    stock=tmp/'stock'
    obj.mkdir()
    stock.mkdir()
    project=args.public.resolve()
    cache=args.cache.resolve()
    prefix='invariants-and-universality/lean/'
    require(git(project,'rev-parse','HEAD')==PIN,'public pin')
    require(git(cache/'.lake/packages/mathlib','rev-parse','HEAD')==MATH,'Mathlib pin')
    require(run(['lean','--githash']).strip()==LEAN,'Lean pin')
    for f in ['lean-toolchain','lake-manifest.json']:
        require(digest(root/f)==digest(cache/f)==digest(project/prefix/f),f)
    book='invariants-and-universality/Source/Boundary-of-Universality.tex'
    require(git(project,'rev-parse',PRINT+':'+book)==BOOK,'printed source mismatch')
    require(git(project,'hash-object',book)==BOOK,'book mismatch')
    tex=(project/book).read_bytes()
    portion=b''.join(tex.splitlines(keepends=True)[3791:3815])
    pins=['public '+PIN,'print '+PRINT,'book '+BOOK,'book_sha256 '+sha256(tex).hexdigest(),
        'lines_3792_3815_sha256 '+sha256(portion).hexdigest(),'mathlib '+MATH,
        'lean '+LEAN,run(['lean','--version']).strip(),'flags '+' '.join(FLAGS),
        'lean_sha256 '+digest(Path(shutil.which('lean'))),
        'leanchecker_sha256 '+digest(Path(shutil.which('leanchecker')))]
    write(out/'pins.txt',pins)
    tree={r.split('\t')[1]:r.split()[2] for r in git(project,'ls-tree','-r',PIN,'--',prefix).splitlines()}
    stockrows=[]
    for line in (root/'stock.tsv').read_text().splitlines():
        name,path,sha,blob=line.split('\t')
        require(tree[prefix+path]==blob==git(project,'hash-object',prefix+path),path)
        require(digest(project/prefix/path)==sha,path)
        m=next((o.resolve() for o in args.objects if (o/(name+'.olean')).exists()),None)
        require(m is not None,'missing published object '+name)
        for ext in ['.olean','.olean.private','.olean.server','.ir']:
            f=m/(name+ext)
            if f.exists():
                (stock/f.name).symlink_to(f)
                stockrows.append('\t'.join((name,ext,digest(f))))
    write(out/'objects.tsv',stockrows)
    libs=[cache/'.lake/packages'/p['name']/'.lake/build/lib/lean'
          for p in json.loads((root/'lake-manifest.json').read_text())['packages']]
    libs.append(Path(run(['lean','--print-prefix']).strip())/'lib/lean')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,stock]+libs)),LEAN_NUM_THREADS='1')
    def check(n):
        text=run(['leanchecker','--verbose',n],src,env)
        require('replaying '+n in text,'module not replayed '+n)
        return '$ leanchecker --verbose '+n+'\n'+text+'exit 0\n'
    builds=[];checks=[]
    with ThreadPoolExecutor(max_workers=1) as pool:
        for n in new+[audit]:
            text=run(['lean',*FLAGS,'-o',str(obj/(n+'.olean')),n+'.lean'],src,env)
            builds.append('\t'.join((n,digest(src/(n+'.lean')),digest(obj/(n+'.olean')),'exit 0')))
            write(out/'strict.tsv',builds)
            print('strict',n,flush=True)
            if n==audit:
                plain=[]
                edges={}
                for l in text.splitlines():
                    if l.startswith('USES '):
                        m,c,v=l[5:].split('\t')
                        edges.setdefault(c,(m,v.split(',') if v else []))
                    elif not l.startswith(('REACH ','AX ')):plain.append(l)
                write(out/'audit.log',plain)
                write(out/'imports.tsv',[l[6:] for l in text.splitlines() if l.startswith('REACH ')])
                write(out/'axioms.tsv',[l[3:] for l in text.splitlines() if l.startswith('AX ')])
                for goal in ['printed_16412','from_16410','from_filter']:
                    seen=set();todo=['IU16410.Spectrum.'+goal]
                    while todo:
                        c=todo.pop()
                        if c in seen or c not in edges:continue
                        seen.add(c);todo.extend(edges[c][1])
                    require('IU16410.ordinarySubsetNames_of_model' in seen,'missing ordinary names')
                    require('IU16410.TraceRealization' not in seen,'trace premise used')
                    require(not any('countable_obstruction' in c for c in seen),'diagonal used')
                    trace=[c for c in seen if 'TraceRealization.' in c]
                    require(trace==['IU16410.TraceRealization.condition_of_generic'],'unexpected trace lemma '+str(trace))
                    write(out/(goal+'.tsv'),['\t'.join([edges[c][0],c,','.join(sorted(set(edges[c][1])&seen))]) for c in sorted(seen)])
                reports=[l for l in plain if l.startswith("'IU16410.Spectrum.")]
                decls=(root/'declarations.tsv').read_text().splitlines()
                require([r.split("'")[1] for r in reports]==[r.split('\t')[-1] for r in decls],'incomplete audit')
            else:require(not text,'unexpected compiler output '+text[:300])
            checks.append(pool.submit(check,n))
        with open(out/'named.log','w') as log:
            for future in checks:log.write(future.result())
    print('named checks complete',flush=True)
    k=run(['lean',*FLAGS,'--run','Kernel16412.lean'],root,env)
    require('PASS '+str(len(new))+' modules' in k,'independent kernel')
    (out/'kernel.log').write_text(k)
    print(k.splitlines()[-1])
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--public',type=Path,required=True,help='public git root with both pins available')
    p.add_argument('--cache',type=Path,required=True,help='matching Lean project with Mathlib and dependencies built')
    p.add_argument('--objects',type=Path,nargs='+',required=True,help='directories of authorized public oleans')
    p.add_argument('--output',type=Path,required=True)
    with tempfile.TemporaryDirectory(prefix='spectrum-') as d:go(p.parse_args(),Path(d))
