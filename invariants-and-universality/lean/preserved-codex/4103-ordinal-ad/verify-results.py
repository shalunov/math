"""Verify hashes, the exact module order, and the named compiler, kernel and axiom receipts."""
from pathlib import Path
import re, hashlib
def contents(name):
    return Path(name).read_text()
def verify_hash(name):
    for line in contents(name).splitlines():
        digest, path = line.split("  ",1)
        assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==digest, path
    print(name,'matches all listed files')
for file in ('manifest.sha256','source.sha256','delta-source.sha256'):
    verify_hash(file)
flags='-j1 --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false'
allowed={'propext','Classical.choice.{u}','Quot.sound.{u}'}
done={'Init'}
for listfile, audit, log in [('modules.txt','IU4103Audit','original.log'),('delta-modules.txt','IU4103DeltaAudit','final-delta.log')]:
    source=contents(audit+'.lean')
    modules=contents(listfile).splitlines()
    receipt=contents(log)
    assert receipt.startswith('Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)')
    assert re.findall(r'^compiler exit 0 (\w+)$',receipt,re.M)==modules
    assert re.findall(r'^kernel exit 0 (\w+)$',receipt,re.M)==modules
    for m in modules:
        assert m not in done
        src=contents(m+'.lean')
        assert set(re.findall(r'^import (\w+)$',src,re.M))<=done
        assert 'lean '+flags+' -o '+m+'.olean '+m+'.lean\n' in receipt
        assert 'leanchecker -v '+m+'\nreplaying '+m+'\nkernel exit 0 '+m+'\n' in receipt
        code=re.sub(r'/-.*?-/|--[^\n]*','',src,flags=re.S)
        assert not re.search(r'\b(sorry|admit|unsafe|native_decide|axiom|opaque)\b',code),m
        done.add(m)
    assert 'leanchecker --fresh -v '+audit+'\nreplaying '+audit+' with --fresh\nfresh exit 0 '+audit+'\n' in receipt
    expected=re.findall(r'^#print axioms (\S+)$',source,re.M)
    seen=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",receipt,re.M)
    assert len(expected)==len(set(expected))
    assert [x for x,_ in seen]==expected
    axioms={item.strip() for _,xs in seen for item in xs.split(',') if item}
    assert axioms<=allowed, axioms
    heads=re.findall(r'^#check (\S+)$',source,re.M)
    assert set(heads)<=set(expected)
    print(log,len(modules),'strict compiler passes,',len(modules),'named kernel replays, fresh kernel pass,',len(heads),'theorem checks,',len(expected),'named axiom checks,',sorted(axioms))
assert 'import exit 0 IU4103DeltaAudit' in receipt
for name in ['countableWORealsOfAD','optimalVector','simultaneousMinimum','targetOfTowerInputs','splittingInjection','cantWellOrder','countableByBlocks','simultaneousOfTowerInputs']:
    assert 'IU4103.'+name in heads
    print('IU4103.'+name,dict(seen)['IU4103.'+name])
print('Final new-process import passed')
print('No declaration named IU4103.simultaneousAttainment')
assert all('theorem simultaneousAttainment' not in contents(m+'.lean') for m in done-{'Init'})
