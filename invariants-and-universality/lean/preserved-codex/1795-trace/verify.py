"""Check artifact bytes, import closure and named evidence without rebuilding."""
from pathlib import Path
import csv, hashlib, re, subprocess, sys
if not __debug__:
    raise RuntimeError('run Python without -O')
root = Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(data).hexdigest()
def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
def rows(rel):
    with (root / rel).open(encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))
def data_for(r):
    if r['commit'] == '-':
        return (root / r['path']).read_bytes()
    if len(sys.argv) == 2:
        return subprocess.check_output(['git','-C',sys.argv[1],'show',r['commit']+':'+r['path']])
    return None
for line in (root / 'SHA256SUMS').read_text().splitlines():
    digest, rel = line.split('  ')
    assert sha((root / rel).read_bytes()) == digest, rel
ordered = rows('source-order.tsv')
sources = {r['module']:r for r in ordered}
assert len(ordered) == len(sources) == 96
edges = {}
for r in ordered:
    mod = r['module']
    deps = [x for x in r['imports'].split(',') if x != 'Aesop' and not x.startswith('Mathlib.')]
    assert set(deps) <= edges.keys(), mod
    edges[mod] = deps
    data = data_for(r)
    if data is not None:
        assert sha(data) == r['sha256'] and git_blob(data) == r['git_blob'], mod
        assert re.findall(r'^(?:public )?import +([\w.]+)',data.decode(),re.M) == r['imports'].split(','), mod
live = set()
def visit(mod):
    if mod in live:
        return
    live.add(mod)
    for dep in edges[mod]:
        visit(dep)
visit('TraceArrayAudit1795')
assert live == sources.keys()
for r in rows('receipts/print.tsv') + rows('receipts/preserved.tsv'):
    data = data_for(r)
    if data is not None:
        assert sha(data) == r['sha256'] and git_blob(data) == r['git_blob']
compiled = rows('receipts/compiled.tsv')
assert {r['module'] for r in compiled} == {k for k,v in sources.items() if v['role'] != 'public'}
for r in compiled:
    mod = r['module']
    assert r['source_sha256'] == sources[mod]['sha256']
    for kind,ext in [('strict','.log'),('kernel','.kernel.log')]:
        log = (root / 'receipts' / (mod+ext)).read_bytes()
        assert sha(log) == r[kind+'_log_sha256'] and r[kind+'_exit'] == '0'
        assert log.endswith(b'exit 0\n')
        if kind == 'kernel':
            assert ('replaying '+mod+'\n').encode() in log
        else:
            assert b'-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false' in log
            assert b'warning:' not in log and b'error:' not in log
axioms = rows('receipts/axioms.tsv')
decls = {r['name'] for r in rows('delta.tsv')}
assert {r['declaration'] for r in axioms} == decls | {
    'IU1794.Extension.missing_face_tables_17_9_4','IU179.printedOfFaceNumbers','IU179.ordinary1795'}
for r in axioms:
    names = r['axioms'].split(',')
    log = (root / 'receipts' / (r['log_module']+'.log')).read_text()
    suffix = ' does not depend on any axioms' if names == ['none'] else ' depends on axioms: ['+', '.join(names)+']'
    assert "'"+r['declaration']+"'"+suffix in log
    assert set(names) <= {'propext','Classical.choice','Quot.sound','none'}
print(f'Passed {len(live)} reachable modules, {len(compiled)} pairs of receipts, {len(axioms)} axiom reports')
print('Public bytes checked against Git' if len(sys.argv) == 2 else 'Public sources referenced by pinned manifest')
