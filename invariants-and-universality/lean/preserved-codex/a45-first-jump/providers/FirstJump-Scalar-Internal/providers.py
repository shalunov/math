"""Additional RR recipes for just the import closure used here. Run in RROOT."""
from pathlib import Path
import re

def obj(m):
    return 'build/' + m.replace('.', '/') + '.olean'

for src in sorted(Path('RR').glob('*.lean')):
    mod = str(src)[:-5].replace('/', '.')
    deps = re.findall(r'^import ([\w.]+)', src.read_text(), re.M)
    print(obj(mod) + ': ' + str(src) + ' ' + ' '.join(obj(x) for x in deps if not x.startswith('Mathlib')))
    print('\t@echo ' + mod + '; LEAN_PATH="$$RROOT/build" lean -j2 -DwarningAsError=true -o $@ $< >logs/final/' + mod +
          '.log 2>&1 || { cat logs/final/' + mod + '.log; exit 1; }')
