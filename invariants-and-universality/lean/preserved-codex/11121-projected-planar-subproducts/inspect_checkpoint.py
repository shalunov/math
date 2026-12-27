"""Check the saved bytes, ordered import closure, positions and original receipts in place."""
from pathlib import Path as P
import json, re, hashlib

if not __debug__:
    raise RuntimeError("Run this check without Python optimization")
here = P(__file__).resolve().parent

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def blob(p):
    b = p.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

def lines(file):
    return (here / file).read_text().splitlines()

def rows(file):
    return [l.split('\t') for l in lines(file)]

def read_json(file):
    return json.loads((here / file).read_text())

manifest = here / 'SHA256SUMS'
files = sorted(p for p in here.rglob('*') if p.is_file() and p != manifest)
assert all(not t.is_symlink() for t in here.rglob('*'))
assert lines('SHA256SUMS') == [sha(p) + '  ' + p.relative_to(here).as_posix() for p in files]
r = here / 'receipts'
assert 'Lean (version 4.35.0' in lines(r / 'toolchain.txt')[0]
assert lines(r / 'toolchain.txt')[1] == 'Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679'
old, closure = rows(r / 'inherited.tsv'), rows(r / 'closure.tsv')
mods, names = lines('modules.txt'), lines('named.txt')
assert len(old) == 215 and len(mods) == 43
order = [a[0] for a in old] + mods
assert len(set(order)) == 258 and [a[0] for a in closure] == order
assert {p.stem for p in (here / 'src').glob('*.lean')} == set(mods)
deps = read_json(r / 'imports.json')
stock = dict(rows(r / 'stock-direct.tsv'))
assert list(deps) == order
pins = rows(r / 'public-pins.tsv')
assert len(pins) == len(old)
for z, (m,commit,path,n,g,h) in enumerate(pins):
    assert [m,n,g,h] == old[z][:4]
    if z < 142:
        rev,sub='c8cf7823f2c00d85bae3d0ee8eda4c58ffc42107','11121-internal-product'
    elif z < 166:
        rev,sub='f2149fde8fb17c52854a8a7169f143dd91a0eb07','11121-internal-fair-product'
    elif z < 211:
        rev,sub='b4cbaabad3b7524b445b698d31cb526039c19b53','11121-planar-random-pairs'
    else:
        rev,sub='540f2cef815a3e067346639d6afb91ae7a259ab4','11122-fixed-condition-cut-bank'
    assert commit == rev and closure[z][2]==commit+'/'+path
    assert path.startswith('invariants-and-universality/lean/preserved-codex/'+sub+'/')
    assert path.endswith('/'+m+'.lean')
assert rows('donor.tsv') == [[m,rev,path,g,h,old[i][4],n] for i,(m,rev,path,n,g,h) in enumerate(pins) if i>=211]
assert sha(here/'donor-overlap.tsv')=='ad9c5dfc8e5bda949b12f1dd6f3f2180f38603e10056af30c60297a8a8ac3fa7'
assert rows('donor-overlap.tsv') == [[m,g,h,o,n,'identical'] for m,n,g,h,o,flag,src,obj in old[:166]+old[211:]]
assert pins[210][4]=='bef7d4e6b18c2db0eaa7fe05f724aa6294eb81a4'
assert blob(here/'src/IU11121ProjectedGround.lean')=='e07cd871d7b48f4981f0c10bdc14f13c357c15b2'
assert sha(r/'public-pins.tsv')=='aeb5422c42937cb7bc29df3e5ff4c13745af9b97f9bc27b7f6c33314f5f03407'
for i, (m,kind,owner,n,g,s,o) in enumerate(closure):
    assert re.fullmatch('[0-9a-f]{40}',g) and re.fullmatch('[0-9a-f]{128}',s+o)
    assert all((d in order[:i]) or (d in stock and d.startswith(('Mathlib.', 'Init.'))) for d in deps[m])
    if i < len(old):
        assert kind == 'inherited' and [m,n,g,s,o,'1'] == old[i][:6]
        if m == 'IU11121InternalProduct':
            assert n == '3590' and g == '1fb6b68ecd355d2509f9b67d973cf0b190456cec'
            assert s == '2e77d8851f8cc10b201452914c958848d3d549e25e02709bff70df0ce67f8a3d'
        if m == 'IU11121GenuineProduct':
            assert g == '8a141bd4bbf86d55953dc3f0b0d6c75cc5934b3a'
            assert s == 'b274ed3fee25b4583ff4abd29832d9cb551a8f791edb1f7cdb7b80510d0aa667'
        if m == 'IU11121Native':
            assert g == '49748150525b02e8ceccad5b52ec474c26958a48'
        continue
    assert kind == 'delta' and owner == 'src/' + m + '.lean'
    p = here / owner
    assert (p.stat().st_size,blob(p),sha(p)) == (int(n),g,s)
    assert deps[m] == re.findall(r'^(?:public |private )?import (?:all )?([.a-zA-Z0-9_]+)',p.read_text(),re.M)
    cc = lines(r / (m + '.compiler.txt'))
    assert cc[0].startswith('lean -j1 -t0 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ')
    assert cc[0].endswith('/'+m+'.olean '+m+'.lean') and cc[-1] == 'compiler exit 0'
    assert not any(re.search(r'(error|warning):',t) for t in cc)
    assert lines(r / (m+'.kernel.txt')) == ['leanchecker -v '+m,'replaying '+m,'kernel exit 0']
seen = set()
def visit(m):
    if m in seen or m not in deps:
        return
    seen.add(m)
    for d in deps[m]:
        visit(d)
visit(mods[-1])
assert seen == set(order)
assert set(stock) == {d for m in deps for d in deps[m] if d not in deps}
run = lines(r / 'run.txt')
assert run[1:-1] == ['PASS '+m for m in mods]
assert run[-1] == 'PASS 258 sources, 43 new modules with compiler and named kernel, 176 named axiom reports.'
positions = rows('positions.tsv')
assert [a[-1] for a in positions] == names and len(names) == len(set(names)) == 176
assert names[-1]=='IU11121.Spectra.projected_ground'
assert len([n for n in positions if n[2]=='theorem'])==132
assert mods[-1]=='IU11121SectionsAudit'
assert lines('src/IU11121SectionsAudit.lean')[0]=='import IU11121ProjectedGround'
for src,num,kind,full in positions:
    decl = lines(here / 'src' / src)[int(num)-1]
    assert kind+' '+full.removeprefix('IU11121.Spectra.') in decl, (full,decl)
report = (r/'IU11121SectionsAudit.compiler.txt').read_text()
ax = read_json(r/'axioms.json')
assert list(ax) == names
for m in names:
    match = re.search(r"'"+re.escape(m)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report)
    assert match,m
    v = re.sub(r'\.\{[^}]*\}','',match.group(1) or '').strip()
    a = [] if not v else [t.strip() for t in v.split(',')]
    assert a == ax[m] and set(a) <= {'propext','Classical.choice','Quot.sound'}
for s in ['IU11121.Spectra.projected_ground','IU11121.Spectra.projected_product','IU11121.Spectra.PairStage','IU11121.Spectra.PointProjection','IU11121.Spectra.CodeProjection','IU11121.Spectra.Subproduct','IU11121.Spectra.PairGeometry','IU11121.Spectra.SectionHits','IU11121.Spectra.quotient_read','IU11121.RealizationSpectra','IU11121.ThreeModels']:
    assert s in report
print('PASS',len(files),'payload hashes,',len(order),'ordered providers,',len(mods),'strict compiler and named kernel pairs')
print('PASS',len(names),'declarations,',sum(t[2]=='theorem' for t in positions),'theorems, allowed axioms',sorted({v for m in ax for v in ax[m]}))
print('New Lean source bytes',sum(int(t[3]) for t in closure if t[1]=='delta'))
print('Manifest bytes',manifest.stat().st_size,'SHA-256',sha(manifest))
print('Total bytes including manifest',sum(t.stat().st_size for t in files+[manifest]))
