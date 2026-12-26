"""Select only public defining material. Does not run Lean or access a network."""
import hashlib
import pathlib
import subprocess
import sys

root = pathlib.Path(__file__).resolve().parent
pins = {row[0]: row[1:] for row in (x.split('\t') for x in
        (root / 'providers.tsv').read_text().splitlines()[1:])}
out = root / 'inputs'
out.mkdir(exist_ok=True)
for name in ['CohenModel', 'IU823Sem', 'IU823Def', 'IU863Sem']:
    path, blob, full = pins[name]
    rev = ('d2ea88cabffc3b2f3ad094d927bb1affed06cfad' if name == 'IU863Sem'
           else 'c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32')
    git = ['git', '-C', sys.argv[1]]
    spec = rev + ':' + path
    assert subprocess.check_output(git + ['rev-parse', spec]).decode().strip() == blob
    raw = subprocess.check_output(git + ['show', spec])
    assert hashlib.sha256(raw).hexdigest() == full
    lines = raw.splitlines(keepends=True)
    if name == 'CohenModel':
        raw = b''.join(lines[:57]) + b'end Sets\nend IU16410\n'
    if name == 'IU823Def':
        raw = b''.join(lines[:25] + lines[101:102] + lines[128:131]) + b'end IU823FO\n'
    file = out / (name + '.lean')
    if file.exists():
        assert file.read_bytes() == raw
    else:
        with file.open('xb') as stream:
            stream.write(raw)
    print(hashlib.sha256(raw).hexdigest(), name)
