"""Stage the MIT Brouwer sources with only their umbrella imports narrowed."""
import re, shutil, sys
from pathlib import Path
lib, vendor, out = map(Path, sys.argv[1:])
mods = re.findall('^public import (Mathlib[.][^ \\n]+)', (lib / 'Mathlib.lean').read_text(),re.M)
roots = ('Mathlib.Tactic', 'Mathlib.Analysis.Convex.', 'Mathlib.Analysis.SpecificLimits.',
         'Mathlib.Analysis.Normed.Module.', 'Mathlib.Combinatorics.SimpleGraph.',
         'Mathlib.Data.PNat.', 'Mathlib.Topology.MetricSpace.')
blocked = {'Mathlib.Data.PFun'}
seen = {}
def bad(m):
    if m in blocked: return True
    if m in seen: return seen[m]
    seen[m] = False
    f=lib / (m.replace('.', '/') + '.lean')
    if not f.exists(): return False
    imports = re.findall(r'^(?:public |meta |private )*import (Mathlib\.[\w.]+)',f.read_text(),re.M)
    seen[m]=any(bad(i) for i in imports)
    return seen[m]
use = [m for m in mods if (m == 'Mathlib.Tactic' or m.startswith(roots[1:])) and not bad(m) and '\ndeprecated_module' not in (lib / (m.replace('.', '/') + '.lean')).read_text()]
assert len(use) >= 60, len(use)
imports = '\n'.join('import '+m for m in use)
(out/'Gametheory').mkdir(parents=True,exist_ok=True)
shutil.copyfile(vendor/'LICENSE',out/'LICENSE')
for f in sorted((vendor/'Gametheory').glob('*.lean')):
    source = f.read_text()
    if source.startswith("import Mathlib\n"):
        source = source.replace('import Mathlib\n','-- Local import selection for compatibility with IUPrintedFiniteSupport871\n'+imports+'\n',1)
    (out/'Gametheory'/f.name).write_text(source)
print('Number of selected imports',len(use))
