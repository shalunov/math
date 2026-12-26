import re, sys, pathlib
d=pathlib.Path(sys.argv[1])
strict, axioms, kernel = [(d/(name+'.log')).read_text() for name in ('strict','axioms','kernel')]
names=pathlib.Path('pins/named.txt').read_text().splitlines()
mods=pathlib.Path('pins/modules.txt').read_text().splitlines()
assert strict.endswith('PASS-strict\n')
assert re.findall(r'^OBJECT [a-f0-9]{64} (\w+)\.olean$',strict,re.M)==mods
assert re.findall(r'^LOAD (\w+) constants \d+$',kernel,re.M)==mods
assert kernel.endswith(f'PASS {len(names)} named theorems\n')
for s in [strict,axioms,kernel]:
    assert 'sorryAx' not in s and 'warning:' not in s and 'error:' not in s
trio={'propext','Quot.sound','Classical.choice'}
assert re.findall(r'^REPLAYED ([^ ]+) checked ',kernel,re.M)==names
for n in names:
    assert "'"+n+"' depends on axioms:" in axioms or "'"+n+"' does not depend on any axioms" in axioms, n
for ax in re.findall(r"depends on axioms: \[([^\]]+)\]",axioms):
    assert set(ax.split(', '))<=trio,ax
print('PASS',len(mods),'modules,',len(names),'named checks and independent replays')
print(next(s for s in kernel.splitlines() if s.startswith('REPLAYED IU311Internal.printed_canonical_3_1_1 ')))
