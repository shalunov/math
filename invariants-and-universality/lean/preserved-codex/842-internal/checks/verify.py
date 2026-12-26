"""Validate the complete build, the imported module map and the two audits."""
from pathlib import Path
import sys,os,hashlib,re,collections
logs=Path(sys.argv[1])
order=Path('checks/order.tsv').read_text().splitlines()
modules=[]
for row in order:
    m,d,imports=row.split('\t')
    assert m not in modules
    assert set(imports.split()) <= set(modules)|{'Mathlib.ModelTheory.Semantics'}
    source=Path(m+'.lean').read_bytes()
    assert hashlib.sha256(source).hexdigest()==d
    assert not re.search(rb'\b(sorry|admit|axiom|unsafe|partial|implemented_by|native_decide|run_tac|extern)\b',source),m
    modules.append(m)
strict=(logs/'strict.log').read_text()
assert 'commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in strict
assert not re.search(r'error:|warning:',strict)
assert re.findall(r'^PASS (\S+)$',strict,re.M)==modules
assert strict.count('lean -t0 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o ')==len(modules)
for row in order:
    m,d,imports=row.split('\t')
    assert 'MODULE %s SHA256 %s IMPORTS %s'%(m,d,imports) in strict
print('PASS strict compilation and source digests for',len(modules),'modules')
roots=[Path(x).resolve() for x in os.environ['LEAN_PATH'].split(':') if x]
imported=set()
owners=collections.Counter()
for line in (logs/'providers.tsv').read_text().splitlines():
    m,p=line.split('\t')
    assert m not in imported,m
    imported.add(m)
    candidates=[(r/(m.replace('.','/')+'.olean')).resolve() for r in roots if (r/(m.replace('.','/')+'.olean')).is_file()]
    assert list(dict.fromkeys(candidates))==[Path(p).resolve()],(m,candidates,p)
    islocal=candidates[0].is_relative_to(roots[0])
    assert islocal==(m in modules),m
    owners[str(candidates[0].parents[m.count('.')])]+=1
assert set(modules)<=imported
assert 'Mathlib.ModelTheory.Semantics' in imported
print('PASS unique providers, source import order, and direct dependencies')
print('Local modules',len(modules),'Stock modules',len(imported)-len(modules),'Total',len(imported))
for x,n in sorted(owners.items()):print(n,x)
named=Path('checks/roots').read_text().splitlines()
assert len(set(named))==len(named)
statement=(logs/'statement.log').read_text()
assert '⋯' not in statement.split('theorem IU842.printed_internal_raw_comparisons_8_4_2')[0]
assert 'error:' not in statement and 'warning:' not in statement
matches=re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]",statement,re.M)
assert [m for m,a in matches]==named
standard={'propext','Classical.choice','Quot.sound'}
assert all(set(a.split(', '))<=standard for m,a in matches)
print('PASS expanded statement and propagated axiom checks for',len(matches),'roots')
kernel=(logs/'kernel.log').read_text()
assert re.findall(r'^PASS (\S+) equal statement, proof and universe parameters$',kernel,re.M)==named
assert set(re.findall(r'^AXIOM (\S+)$',kernel,re.M))==standard
print('PASS fresh kernel equality for',len(named),'roots')
print('Whole endpoint',next(m for m in named if '.printed_internal_raw' in m))
