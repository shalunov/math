#!/usr/bin/env python3
"""Offline source and evidence check. Optional isolated replay under a pinned Lean environment."""
from pathlib import Path
import os, argparse, csv, hashlib, re, subprocess
p=Path(__file__).resolve().parent
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def check(ok,context):
    if not ok:
        raise SystemExit('failed '+str(context))
def table(s):
    with (p/s).open(encoding='utf-8') as f:
        return list(csv.DictReader(f,delimiter='\t'))
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--replay-to',type=Path,help='optional full clean build in a new directory in an already installed pinned Lean and Mathlib environment')
args=ap.parse_args()
for row in (p/'SHA256SUMS').read_text().splitlines():
    digest,name=row.split('  ',1)
    check(sha(p/name)==digest,name)
ext=table('manifest/external.tsv')
project=table('manifest/replay-order.tsv')
fresh={r['module']:r for r in table('receipts/checks.tsv')}
check((len(ext),len(project),len(fresh))==(4195,185,23),'counts')
seen=set(r['module'] for r in ext)
check({r['module'] for r in project}=={s.stem for s in (p/'src').glob('*.lean')},'sources')
for r in project:
    m=r['module']
    check(m not in seen,m)
    path=p/r['path']
    data=path.read_bytes()
    check(sha(path)==r['source_sha256'],m)
    check(hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==r['git_blob'],m)
    deps=re.findall(r'(?m)^(?:public )?import\s+([\w.]+)',data.decode())
    check(set(deps)<=seen and ','.join(deps)==r['direct_imports'],m)
    seen.add(m)
    check((m in fresh)==(r['origin'] in ['selector','ordinary1795','audit']),m)
    if m in fresh:
        e=fresh[m]
        check(e['compiler_exit']==e['kernel_exit']=='0',m)
        for k in ['source_sha256','object_sha256']:
            check(e[k]==r[k],m)
        for k in ['compiler_log','kernel_log']:
            log=p/e[k]
            v=log.read_text()
            check(sha(log)==e[k+'_sha256'] and v.endswith('exit 0\n'),log)
            if k=='compiler_log':
                check('--trust=0' in v and '-DwarningAsError=true' in v,log)
            else:
                check('replaying '+m+'\n' in v,log)
audit=(p/'receipts/AuditSelectors1796.log').read_text()
used=set(re.findall(r'(?m)^Reachable module (.*)$',audit)) | {'AuditSelectors1796'}
check(used==seen and len(used)==4380,'exact closure')
msg='Standard axiom audit passed on 320 declarations across all 22 new proof modules.'
check(msg in audit and 'sorryAx' not in audit,'audit')
ax=table('receipts/axioms.tsv')
check(len(ax)==27 and all(set(r['axioms'].split(', '))<={'propext','Classical.choice','Quot.sound'} for r in ax),'axioms')
print('PASS. 185 Lean sources, 4195 pinned external modules, 23 fresh compiler and named kernel receipts.')
print(msg)
if args.replay_to:
    check(subprocess.check_output(['lean','--githash'],text=True).strip()=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc','lean')
    dest=args.replay_to.absolute()
    dest.mkdir(parents=True,exist_ok=False)
    env=dict(os.environ)
    search=[str(Path(d).resolve()) for d in env.get('LEAN_PATH','').split(os.pathsep) if d]
    for r in project:
        check(not any((Path(d)/(r['module']+'.olean')).exists() for d in search),r['module']+' also appears on supplied LEAN_PATH')
    env['LEAN_PATH']=os.pathsep.join([str(dest)]+search)
    env['LEAN_NUM_THREADS']='2'
    for r in project:
        m=r['module']
        print('building and replaying',m,flush=True)
        lean=['lean','--trust=0','-j2','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',str(dest/(m+'.olean')),m+'.lean']
        with (dest/(m+'.log')).open('w') as f:
            subprocess.run(lean,cwd=p/'src',env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
        with (dest/(m+'.kernel')).open('w') as f:
            subprocess.run(['leanchecker','-v',m],cwd=dest,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    check(msg in (dest/'AuditSelectors1796.log').read_text(),'new audit')
    print('Full isolated replay completed.')
