"""Specialize the pinned RR verifier to our import and theorem roots."""
import hashlib
import os
from pathlib import Path

src = Path(os.environ['RROOT']) / 'KernelAtlas.lean'
data = src.read_bytes()
assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == '9b983ca28762e2da760ecfe11fbf26735a23e1ba'
s = data.decode()
s = s[:s.index('  (`RR).isPrefixOf')] + '  (`FirstJump.Scalar.Internal).isPrefixOf m\n\n' + s[s.index('def uses'):]
roots = Path('targets.txt').read_text().splitlines()
s = s[:s.index('def roots')] + 'def roots := [' + ', '.join('`' + n for n in roots) + ']\n\n' + s[s.index('def run '):]
s = s.replace('#[{module := `PrintedCheck}, {module := `InternalCheck}]', '#[{module := `FirstJump.Scalar.Internal.Receipt}]')
print(s)
