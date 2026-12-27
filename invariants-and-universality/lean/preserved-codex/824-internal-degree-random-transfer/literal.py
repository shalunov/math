"""Literal presentation audit against checked objects with all implicit proof arguments."""
from verify import *
assert __debug__
e=out/'literal'
manifest=log/'manifest.json'
assert json.loads(manifest.read_text())['endpoint']==endpoint and sha(w/'verify.py')==json.loads(manifest.read_text())['verification_sha256']
e.mkdir()
cfg=(log/'Types.lean').read_text().split('#print ',1)[0]+'''set_option pp.proofs true
set_option pp.maxSteps 6000000
set_option pp.explicit true
set_option pp.fieldNotation false
set_option pp.notation false
set_option maxHeartbeats 5000000
'''
origin=['IU16410.Sets','IU16410.Sets.Map','IU16410.Sets.Equinum','IU16410.Sets.Ordinal',
        'IU16410.Formula','IU16410.Formula.holds','IU16410.push']
origin+=['Brief824.Indexed.O','Brief824.Indexed.pair','Brief824.Indexed.zero','Brief824.Indexed.one','Brief824.Indexed.two',
        'Brief824.Relative.pureZFC','Brief824.Relative.choice','Brief824.Relative.inside','Brief824.Relative.sharesOrdinals',
        'Brief824.Relative.wellOrder','Brief824.UnionCode.Borel','Brief824.UnionCode.plain','Brief824.UnionCode.accepts',
        'Brief824.Ordinary.test','Brief824.Abacus.computes','Brief824.Circuit.correct','Brief824.Game.strategy','Brief824.Game.describes',
        'Brief824.Game.turns','Brief824.Game.defeat','Brief824.Game.testCode','Brief824.Run.run','Brief824.Oracle.trace']
srcText=cfg+''.join('#print '+n+'\n' for n in origin)
srcText+=(log/'Types.lean').read_text()[(log/'Types.lean').read_text().index('#print '):]
srcText+='#print '+endpoint+'\n#print axioms '+endpoint+'\n'
f=e/'Expanded.lean'
f.write_text(srcText)
cmd=flags+[str(f)]
k=subprocess.run(cmd,capture_output=True,env=env,text=True)
(e/'Expanded.log').write_text('LEAN_PATH='+env['LEAN_PATH']+'\n$ '+repr(cmd)+'\n'+k.stdout+k.stderr+'\nexit '+str(k.returncode)+'\n')
print('Literal receipt bytes',len(k.stdout.encode()),'omissions',k.stdout.count('⋯'))
if k.returncode:print('\n'.join(x[:180] for x in k.stdout.splitlines() if 'error' in x)[:1400])
k.check_returncode()
assert '⋯' not in k.stdout and not k.stderr
assert ax_status(k.stdout,[endpoint])==json.loads(manifest.read_text())['axioms']
print(sha(e/'Expanded.log'))
