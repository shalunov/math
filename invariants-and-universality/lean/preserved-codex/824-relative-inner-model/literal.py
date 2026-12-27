"""Literal presentation audit against checked objects with all implicit proof arguments."""
from verify import *
assert __debug__
e=out/'literal'
manifest=log/'manifest.json'
assert sha(manifest)=='826615a7eaf6dc75aee149e77f79cc520cdf708c9f4c441895d1cb013b5c53f8'
cfg=(log/'Types.lean').read_text().split('#print ',1)[0]+'''set_option pp.proofs true
set_option pp.maxSteps 1000000
set_option pp.explicit true
set_option pp.fieldNotation false
set_option pp.notation false
set_option maxHeartbeats 5000000
'''
origin=['IU16410.Sets','IU16410.Sets.Map','IU16410.Sets.Equinum','IU16410.Sets.Ordinal',
        'IU16410.Formula','IU16410.Formula.holds','IU16410.push']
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
