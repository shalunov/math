#!/usr/bin/env python3
"""Validate the archive. With --replay, check only its 45 new Lean files."""
import argparse, csv, hashlib, os, re, subprocess, tempfile
from pathlib import Path
if not __debug__:raise SystemExit("Use normal Python without -O")
root=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rows(n):return list(csv.DictReader((root/n).open(),delimiter='\t'))
def run(cmd,where,env=None):
 r=subprocess.run(cmd,cwd=where,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
 if r.returncode:print(r.stdout.decode()[-4000:]);r.check_returncode()
 return r.stdout
def audit(text):
 assert 'Checked 549 declarations in 44 new modules.' in text
 assert "'IU.Model1636.Extension.successive_extension' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
 assert 'sorryAx' not in text
ap=argparse.ArgumentParser()
ap.add_argument('--replay',action='store_true')
ap.add_argument('--objects',type=Path,action="append",help="provider object directory, repeat in LEAN_PATH order")
ap.add_argument('--stock-path',help='colon-delimited path of stock Lean libraries, including pinned Mathlib')
ap.add_argument('--checkout',action='append',default=[],help='REVISION=PATH to check any of the five public source roots')
a=ap.parse_args()
checks=dict(x.split('=',1) for x in a.checkout)
for line in (root/'SHA256SUMS').read_text().splitlines():
 expected,member=line.split('  ',1)
 assert sha(root/member)==expected,member
seen=set()
pub=rows('imports.tsv')
assert len(pub)==702
assert set(checks)<={r['revision'] for r in pub}
for r in pub:
 m=r['module']
 assert m not in seen
 seen.add(m)
 if a.objects:
  sub=m.replace('.','/')+'.olean'
  p=next(o/sub for o in a.objects if (o/sub).is_file())
  assert sha(p)==r['object_sha256'],p
 if r['revision'] in checks:
  p=Path(checks[r['revision']])/r['path']
  assert sha(p)==r['sha256'],p
  assert hashlib.sha1(b'blob '+str(p.stat().st_size).encode()+b'\0'+p.read_bytes()).hexdigest()==r['git_blob']
src=rows('sources.tsv')
order=(root/'order.txt').read_text().split()
assert len(order)==44 and [r['module'] for r in src]==order+['AuditExtension1636']
edges=[]
for r in src:
 m=r['module']
 f=root/'src'/(m+'.lean')
 assert m not in seen and sha(f)==r['sha256']
 assert r['kernel_exit']==r['strict_exit']=='0'
 code=re.sub(r'/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"','',f.read_text(),flags=re.S)
 assert not re.search(r'\b(?:sorry|axiom|admit|native_decide|unsafe|implemented_by)\b',code),m
 for line in f.read_text().splitlines():
  if line.startswith('import '):
   n=line.split()[1]
   assert n in seen or n.startswith(('Mathlib.','Lean.'))
   edges.append(dict(module=m,direct_import=n))
 seen.add(m)
 receipt=(root/'receipts'/(m+'.log')).read_text()
 assert not any(s in receipt for s in ['warning:','error:','error(','sorryAx'])
 assert (root/'receipts'/(m+'.kernel.log')).read_text().splitlines()==['replaying '+m]
assert edges==rows('direct-imports.tsv')
audit(receipt)
axs=rows('receipts/axioms.tsv')
assert len(axs)==549 and {x['module'] for x in axs}==set(order)
for x in axs:
 assert '\t'.join(x.values()) in receipt.splitlines()
 assert set(x['axioms'][2:-1].split(', '))<={'','propext','Quot.sound','Classical.choice'}
print('PASS. 702 pinned inputs, 44 proof files plus audit, 549 declaration checks, 45 paired receipts.')
if not a.replay:raise SystemExit
if not a.objects or not a.stock_path:ap.error('Supply --objects and --stock-path with --replay')
stock=root/'stock'
assert run(['lean','--githash'],stock).decode().strip()=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
assert any((Path(p)/'Mathlib').is_dir() and
 run(['git','rev-parse','HEAD'],Path(p).parents[3]).decode().strip()=='56a005855ea17e0b0958f73ec801ae140b0a1679'
 for p in a.stock_path.split(':') if p)
out=Path(tempfile.mkdtemp(prefix='iu1636-interpret-'))
provider=os.pathsep.join(str(o.resolve()) for o in a.objects)
env=dict(os.environ,LEAN_PATH=f'{out}:{provider}:{a.stock_path}')
print('New logs and objects in',out)
for r in src:
 m=r['module']
 cmd=['lean','--trust=0','-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true',
      '-o',str(out/(m+'.olean')),m+'.lean']
 result=run(cmd,root/'src',env)
 (out/(m+'.log')).write_bytes(result)
 if m=='AuditExtension1636':audit(result.decode())
 replay=run(['leanchecker','-v',m],stock,env)
 (out/(m+'.kernel.log')).write_bytes(replay)
 assert 'replaying '+m in replay.decode().splitlines()
 print('PASS',m,flush=True)
