"""Compare the isolated sources with a local pinned lean/measure directory."""
import hashlib
import json
from pathlib import Path
import re
import sys

base = Path(sys.argv[1])
here = Path(__file__).parent

def source(name, blob):
    data = (base / (name + '.lean')).read_bytes()
    digest = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
    if digest != blob:
        raise ValueError(f'{name} has an unexpected Git blob {digest}')
    return data.decode('utf-8')

source('Solution', '3229ddcda71820f4e641a7e0b12449dd3cc8277c')
source('MeasureGeometry', '24f42edb4f33887400ad14e6fcbdc3f45c2697c6')
for line in (here / 'receipts/Ranges.tsv').read_text().splitlines():
    name, blob, ranges = line.split('\t')
    lines = source(name, blob).splitlines()
    used = []
    for i, j in json.loads(ranges):
        used.extend(lines[i-1:None if j == -1 else j])
    selected = '\n'.join(used)
    selected = re.sub(r'^public import (Concentration|GeneratingObservations|FiniteSimplex)$',
                      r'public import LRDonor.\1', selected, flags=re.M)
    selected = selected.replace('public import DisjointObservations', 'public import LRDonor.RecoverableLabels')
    if name == 'MeasureSigmaJoin':
        selected += '\nend InvariantsAndUniversality.MeasureGeometry'
    if selected.rstrip() != (here / 'LRDonor' / (name + '.lean')).read_text().rstrip():
        raise ValueError('source mismatch in ' + name)
    print(name + ' matches')
