import sys, re, pathlib
log=pathlib.Path(sys.argv[1])/'axioms.log'
text=log.read_text()
req=re.findall(r'^#print axioms (\S+)',pathlib.Path('audit/Axioms.lean').read_text(),re.M)
ok=set()
for name,proven,used in re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",text):
    assert not used or set(used.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'},(name,used)
    ok.add(name)
assert set(req)==ok, (set(req)-ok,ok-set(req))
print('allowed-axiom reports:',len(ok))
