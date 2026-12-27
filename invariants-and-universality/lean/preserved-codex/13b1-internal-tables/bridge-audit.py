import pathlib, re, sys
names = set(re.findall(r'^#print axioms (.*)$', pathlib.Path("BridgeAudit.lean").read_text(), re.M))
raw = pathlib.Path(sys.argv[1]).read_text()
reported = {}
for name, plain, used in re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",raw):
    reported[name] = {a.strip() for a in used.split(',') if a.strip()}
assert names and names == set(reported), (names-set(reported),set(reported)-names)
for name, used in reported.items():
    assert used <= {'propext','Classical.choice','Quot.sound'}, (name,used)
print("PASS", len(names), "named declarations, only the three standard axioms permitted")
