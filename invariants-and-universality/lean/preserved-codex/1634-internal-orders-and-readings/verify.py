"""Adapted from the public 1634-forcing verifier. Strictly check the delta against existing, hash-bound Lean imports."""
from pathlib import Path
import argparse, csv, hashlib, os, subprocess, re

ROOT=Path(__file__).resolve().parent
MATH='20ba16cae93478f347fd2330900ad6e127cbdc76'
MATHLIB='56a005855ea17e0b0958f73ec801ae140b0a1679'
LEAN='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
OPTIONS=['-t0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
def check(v,m):
    if not v: raise RuntimeError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def file(n,ext):return Path(n.replace('.','/')+ext)
def imports(b):
    return set(re.findall(r'^(?:(?:public|meta|private) )*import ([a-zA-Z0-9_.]+)',b.decode(),re.M))
def git(repo,*args):
    return subprocess.check_output(['git','-C',repo,*args])
def check_inputs(repo,libs,stage):
    paths={line.split('\t')[1]:line.split()[2] for line in
        git(repo,'ls-tree','-r',MATH,'invariants-and-universality/lean').decode().splitlines()}
    with (ROOT/'manifest.tsv').open() as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    graph={}
    delta=[]
    allnames={r['module'] for r in rows}
    with subprocess.Popen(['git','-C',repo,'cat-file','--batch'],
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        for r in rows:
            n=r['module']
            check(n not in graph,'duplicate '+n)
            if r['origin'] in ('forcing','ground'):
                check(paths.get(r['path'])==r['git_blob'],'pinned path '+n)
                proc.stdin.write((r['git_blob']+'\n').encode())
                proc.stdin.flush()
                header=proc.stdout.readline().split()
                check(len(header)==3 and header[1]==b'blob','missing blob '+n)
                b=proc.stdout.read(int(header[2]))
                proc.stdout.read(1)
            else:
                b=(ROOT/r['path']).read_bytes()
            check(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['git_blob'],'blob '+n)
            check(sha(b)==r['source_sha256'],'source digest '+n)
            deps=imports(b)
            check(deps==set(r['direct_imports'].split()),'source imports '+n)
            check(deps&allnames<=graph.keys(),'source order '+n)
            graph[n]=deps&allnames
            if r['origin']=='delta':
                check(not re.search(r'\b(?:sorryAx|admit|sorry|unsafe|native_decide|axiom)\b',b.decode()),n)
                delta.append(n)
                continue
            rel=file(n,'.olean')
            matches=[lib/rel for lib in libs if (lib/rel).is_file()]
            source=next((p for p in matches if sha(p.read_bytes())==r['input_object_sha256']),None)
            check(source is not None,'supply verified input object '+n)
            if r['origin']=='port':
                check(source==libs[0]/rel,'supply the generated Mathlib overlay first')
                continue
            dest=stage/rel
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.symlink_to(source)
            for ext in ['.ir','.olean.private','.olean.server']:
                sibling=source.with_suffix(ext)
                if sibling.exists():dest.with_suffix(ext).symlink_to(sibling)
        proc.stdin.close()
    check(proc.returncode==0,'git object retrieval')
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        for m in graph[n]:visit(m)
    visit('InternalReadings1634')
    check(seen=={r['module'] for r in rows if r['scope']=='entry'},'entry closure')
    check(delta==(ROOT/'order.txt').read_text().split(),'delta order')
    print(len(rows)-len(delta),'verified source/object inputs,',len(seen),'entry modules',flush=True)
    return delta
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('repo',type=Path)
    ap.add_argument('mathlib',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('input_libs',type=Path,nargs='+')
    args=ap.parse_args()
    ml=args.mathlib.resolve()
    out=args.output.resolve()
    check(git(ml,'rev-parse','HEAD').decode().strip()==MATHLIB,'Mathlib pin')
    check(subprocess.check_output(['lean','--githash']).decode().strip()==LEAN,'Lean pin')
    for r in csv.DictReader((ROOT/'mathlib-ports.tsv').open(),delimiter='\t'):
        original=git(ml,'show',MATHLIB+':'+r['source'])
        check(sha(original)==r['public_sha256'],'stock mathlib source')
        check(sha((ROOT/'zfc'/r['source']).read_bytes())==r['generated_sha256'],'ported source')
    out.mkdir(parents=True,exist_ok=False)
    inp=out/'input'
    lib=out/'lib'
    receipt=out/'receipt'
    for p in (inp,lib,receipt):p.mkdir()
    mods=check_inputs(args.repo,[p.resolve() for p in args.input_libs],inp)
    search=[lib,inp,args.input_libs[0].resolve(),ml/'.lake/build/lib/lean',*sorted((ml/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)),LEAN_NUM_THREADS='1')
    version=subprocess.check_output(['lean','--version'],env=env).decode().strip()
    (receipt/'toolchain.txt').write_text(f'{version}\nLean {LEAN}\nMathlib {MATHLIB}\nshalunov/math {MATH}\n'+
        'lean '+' '.join(OPTIONS)+' -o OBJECT SOURCE\nleanchecker --verbose MODULE\n')
    def run(cmd,cwd,log):
        r=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True)
        data=r.stdout+r.stderr
        (receipt/log).write_bytes(data)
        check(r.returncode==0 and not any(x in data for x in (b'error:',b'warning:',b'sorryAx')),
              log+'\n'+data.decode(errors='replace')[-2000:])
        return data.decode()
    with (receipt/'checks.tsv').open('w') as f:
        print('module','source_sha256','object_sha256','strict_exit','named_kernel_exit',sep='\t',file=f)
        for n in mods:
            src=ROOT/'src'/file(n,'.lean')
            obj=lib/file(n,'.olean')
            data=run(['lean',*OPTIONS,'-o',str(obj),src.name],src.parent,n+'.compiler.log')
            if n=='AuditInternal1634':
                lines=[line for line in data.splitlines() if line.startswith('verified\t')]
                check(len(lines)>0 and {line.split('\t')[1] for line in lines}==set(mods[:-1]),'audit modules')
                check("'IU1634.Internal.internal_orders' depends on axioms:" in data,'entry audit')
                (receipt/'axioms.tsv').write_text('module\tdeclaration\taxioms\n'+
                    ''.join(x.split('\t',1)[1]+'\n' for x in lines))
                print('audited',len(lines),'declarations',flush=True)
            result=run(['leanchecker','--verbose',n],lib,n+'.kernel.log')
            check('replaying '+n in result.splitlines(),'kernel name '+n)
            print(n,sha(src.read_bytes()),sha(obj.read_bytes()),0,0,sep='\t',file=f,flush=True)
            print('strict and kernel PASS',n,flush=True)
    print('PASS',len(mods),'delta modules only')
if __name__=='__main__':main()
