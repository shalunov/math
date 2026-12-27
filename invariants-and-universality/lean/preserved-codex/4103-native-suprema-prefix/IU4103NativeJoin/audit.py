import re,sys
from pathlib import Path
modules=Path("new-modules.txt").read_text().splitlines()
names=[]
theorems=[]
out=["import IU4103NativeJoin","set_option autoImplicit false","set_option relaxedAutoImplicit false","set_option pp.universes true"]
for m in modules[:-1]:
    src=Path("src/"+m+".lean").read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',src)
    for kind,n in re.findall(r'^(theorem|structure|def) ([\w.]+)',src,flags=re.M):
        name="IU4103."+n
        names.append(name)
        if kind=="theorem":
            theorems.append(name)
        out.append("#check "+name)
        out.append("#print axioms "+name)
for n in ('IU4102.Native.towerRowMono','IU4103.countableWORealsOfAD','IU4103.fixedVectorUpperOfGeometry','IU4103.compression','IU4103.optimalTable'):
    out.extend(["#check "+n,"#print axioms "+n])
for n in ('IU4103.target','IU4103.simultaneous','IU4103.countablyManyNoMaxTargets','IU4103.wellOrderable','IU4103.exceptional','IU4103.PrefixGeometry','IU4103.IsUpper','IU4103.PrefixProgram','IU4103.readCuts','IU4103.SupremumTables','IU4103.ordinalSupremum','IU4102.sup','IU4102.tail','IU4102.adm','IU4102.cost','IU4102.legal'):
    out.append("#print "+n)
source='\n'.join(out)+'\n'
audit=Path('src/IU4103NativeChecks.lean')
if sys.argv[1:] == ['--generate']:
    audit.write_text(source)
else:
    assert audit.read_text()==source
    checks=Path('logs/IU4103NativeChecks.strict.log').read_text()
    laws={'propext','Classical.choice','Quot.sound'}
    aud=[l.split()[-1] for l in out if l.startswith('#print axioms ')]
    for name in aud:
        hit=re.findall("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",checks)
        assert len(hit)==1,(name,hit)
        assert not hit[0] or {a.removesuffix('.{u}') for a in hit[0].split(', ')}<=laws,(name,hit[0])
    for m in modules:
        for status in ['strict','kernel']:
            s=Path('logs/'+m+'.'+status+'.log').read_text()
            assert s.endswith(m+' '+status+' exit 0\n')
            if status=='kernel':
                assert ('replaying '+m+'\n') in s
    assert Path("logs/fresh-import.log").read_text().endswith("fresh import exit 0\n")
    print(len(modules),'new modules, strict compiler and named stock kernel OK')
    print('fresh process strict import OK')
    print(len(theorems),'new theorem heads,',len(names),'new declaration audits,',len(aud)-len(names),'upstream axiom audits')
    print('All audited dependencies are subsets of',sorted(laws))
print('New theorem names:')
print('\n'.join(theorems))
