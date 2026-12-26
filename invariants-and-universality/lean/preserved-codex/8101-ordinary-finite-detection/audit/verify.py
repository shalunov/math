"""Source and receipt check. Does not invoke Lean, modify inputs or access the network."""
import argparse, csv, hashlib, os, re, subprocess
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--packages',type=Path,help='absolute path of Lake packages directory')
parser.add_argument('--lean-root',type=Path,help='absolute path of Lean release')
parser.add_argument('--book-git',type=Path,help='Git repository with manuscript and book revisions')
arg=parser.parse_args()
def check(ok,reason):
    if not ok: raise ValueError(reason)
def data(p): return Path(p).read_bytes()
def sha(b): return hashlib.sha256(b).hexdigest()
def digest(p): return sha(data(p))
def rows(p):
    with open(p,encoding='utf-8') as f: return list(csv.DictReader(f,delimiter='\t'))
def sums(p):
    for line in (p/'SHA256SUMS').read_text().splitlines():
        val,name=line.split('  ',1)
        check(digest(p/name)==val,p/name)
for p in map(Path,['.','inputs/negative','inputs/8102']):sums(p)
pins={r['package']:r['revision'] for r in rows('final/pins.tsv')}
check(pins['manuscript']=='6fcbf322f7427c66d562949b1380a8b2cf5c36c9','manuscript')
check(pins['book']=='1c0e64a049f92c85189bf3eb685820ef40514e41','public source revision')
check(pins['mathlib']=='56a005855ea17e0b0958f73ec801ae140b0a1679','mathlib')
check(pins['lean4']=='eb6cafb7290e8bd5f2937522d8d804f58f02bafc','lean')
public=rows('final/public.tsv')
for r in public:
    b=data(r['archive_path'])
    check(sha(b)==r['sha256'],r)
    check(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==r['git_blob'],r)
    if arg.book_git:
        blob=subprocess.check_output(['git','-C',arg.book_git,'rev-parse',r['revision']+':'+r['public_path']],text=True)
        check(blob.strip()==r['git_blob'],r)
check(b''.join(data('printed/InvariantChoice.tex').splitlines(True)[1514:1633])==data('printed/8.10.1.tex'),'lines')
print('Verified both parent manifests, the archive checksums, printed lines and',len(public),'public files.')
graph=rows('final/dependencies.tsv')
headers=Path('final/headers.tsv').read_text().splitlines()
check(len(headers)==len(graph)==4868,'headers')
seen=set()
custom=[]
checked=0
for n,(r,h) in enumerate(zip(graph,headers),1):
    mod,imp=h.split('\t')
    check(r['module']==mod and int(r['order'])==n,r)
    refs=[int(i) for i in r['direct_import_rows'].split(',') if i]
    check(all(0<i<n for i in refs),r)
    check([graph[i-1]['module'] for i in refs]==list(dict.fromkeys(x for x in imp.split(',') if x)),r)
    path=Path(r['path'])
    pkg=r['package']
    if pkg in {'book','negative','local'}:
        custom.append(r)
    elif pkg=='lean4':
        if not arg.lean_root:continue
        path=arg.lean_root/'src/lean'/path.relative_to('src')
    else:
        check(pkg in pins,pkg)
        if not arg.packages:continue
        if pkg not in seen:
            version=subprocess.check_output(['git','-C',arg.packages/pkg,'rev-parse','HEAD'],text=True)
            check(version.strip()==pins[pkg],pkg)
            seen.add(pkg)
        path=arg.packages/pkg/path
    check(digest(path)==r['sha256'],path)
    checked+=1
print('Ordered dependency records',len(graph),'source digests checked',checked)
logs=rows('final/checks.tsv')
check(len(logs)==len(custom)==111,'non-stock records')
hist={r['module']:r['olean_sha256'] for r in rows('inputs/8102/Receipts.tsv')}
hist.update({r['module']:r['object_sha256'] for r in rows('inputs/negative/final/kernels.tsv')})
hist['Printed8102']=next(x.split()[0] for x in Path('inputs/8102/Compile.run').read_text().splitlines() if x.endswith('  Printed8102.olean'))
for line in Path('inputs/8102/inputs.sha256').read_text().splitlines():
    hashval,name=line.split()
    if name.startswith('LN') and name.endswith('.olean'): hist[name[:-6]]=hashval
new=set()
for r,g in zip(logs,custom):
    m=r['module']
    check([r[k] for k in ('order','module','source','source_sha256')]==[g[k] for k in ('order','module','path','sha256')],m)
    log=data(r['receipt'])
    check(sha(log)==r['receipt_sha256'] and r['source_sha256'].encode() in log and log.endswith(b'exit 0\n'),m)
    if m in hist:
        check(hist[m]==r['prior_object_sha256']==r['object_sha256'],m)
    if r['kernel']:
        kl=data(r['kernel'])
        check(sha(kl)==r['kernel_sha256'] and r['source_sha256'].encode() in kl and r['object_sha256'].encode() in kl,m)
        check(kl.endswith(('replaying '+m+'\nexit 0\n').encode()),m)
    if r['role']=='new':
        new.add(m)
        src=data(r['source'])
        check(b'--trust=0 -DautoImplicit=false -DwarningAsError=true' in log and bool(r['kernel']),m)
        check(not re.search(rb'\b(unsafe|axiom|sorry|admit|sorryAx|native_decide|run_tac|set_option)\b|warning:|error:',log+src),m)
        check(src.count(b'#print axioms')==log.count(b'depends on axioms'),m)
check(len(new)==4 and len(hist)==29,'module counts')
for stem,src,raw in [('axioms','Axioms.lean','axioms.raw'),('headers','Imports.lean','headers.tsv')]:
    record=Path('final/'+stem+'.log').read_text()
    check(digest('audit/'+src) in record and digest('final/'+raw) in record and record.endswith('exit 0\n'),src)
a=Path('final/axioms.raw').read_text().splitlines()
check(a[0]=='trust 0','audit trust')
scan=[x.split('\t') for x in a if x.startswith('checked\t')]
check(len(scan)==32 and {r[1] for r in scan}==new,'scan')
for _,m,c,deps in scan:
    check(set(deps.split(','))<={'','propext','Classical.choice','Quot.sound'},c)
direct={x.split('\t')[1]:set(x.split('\t')[2].split(',')) for x in a if x.startswith('direct\t')}
check('IU8101.category_obstruction' in direct['FD.FiniteDetection.category_witness'],'category source')
check('FD.singular_borel_8102' in direct['FD.FiniteDetection.measure_witness'],'measure source')
check({'FD.FiniteDetection.category_witness','FD.FiniteDetection.measure_witness','FD.measure_detect','FD.measure_cover','FD.category_detect','FD.category_cover'}<=direct['FD.printed_finite_detection_8_10_1'],'endpoint')
print('Verified 111 receipts, 29 historical object matches, 4 strict compiler and kernel pairs, 32 audited declarations and both joins.')
