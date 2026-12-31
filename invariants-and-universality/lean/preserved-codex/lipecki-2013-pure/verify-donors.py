"""Supply a local copy of the pinned invariants-and-universality directory."""
import hashlib
import json
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
here = Path(__file__).parent
for row in (here / 'receipts/Ranges.tsv').read_text().splitlines():
    name, blob, path, ranges = row.split('\t')
    data = (root / path).read_bytes()
    actual = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
    if actual != blob:
        raise ValueError(f'{path} has the wrong blob {actual}')
    lines = data.decode('utf-8').splitlines()
    selected = []
    for lo, hi in json.loads(ranges):
        selected.extend(lines[lo-1:None if hi == -1 else hi])
    s = '\n'.join(selected)
    s = re.sub(r'^import (MeasureSigmaJoin|PrintedPureBandCylinder1173|PrintedPureBandStoneCube1173)$',
               r'import PureDonor.\1', s, flags=re.M)
    if name == 'Base':
        s = 'import PureDonor.MeasureSigmaJoin\n' + s
    if name == 'PrintedPureBandStoneCube1173':
        s = s.replace('import PureDonor.PrintedPureBandCylinder1173',
                      'import PureDonor.PrintedPureBandCylinder1173\nimport PureDonor.Base')
    if s.rstrip() != (here / 'PureDonor' / (name + '.lean')).read_text().rstrip():
        raise ValueError('donor mismatch in ' + name)
    print(name, actual, 'matches')
